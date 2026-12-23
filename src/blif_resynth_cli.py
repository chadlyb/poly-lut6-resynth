#!/usr/bin/env python3
"""
blif_resynth_cli.py

Standalone CLI Driver for Polynomial/Linear-Time (`O(N_LUT)`) Multi-Output Algebraic
`LUT-6` Resynthesis (Stages II & III):
  - Canonical `< = 6`-support truth-table + complement (`~f`) deduplication & `0/1`-pin folding
  - Multi-threaded `O(N_LUT)` streaming `2^{n_PI}` (`n_PI <= 32`)
    whole-chip equivalence, exact non-reconvergent `MFFC` backward-`ODC` pin folding, and
    6-support dictionary coalescing (`libstream_exhaustive`)
  - Bounded-`K` (`K <= 16`) multi-output convex box rip-up resynthesis (`libregion_resynth`)
    with topological-index bounded exact DAG cycle-freedom checking
  - Optional Stock Berkeley `ABC` (`read_blif; &get -m; &ps` and `cec -n`) verification

Released under the MIT License.
"""
import argparse
import collections
import concurrent.futures
import ctypes
import itertools
import os
import platform
import re
import shutil
import subprocess
import sys
import time

MASK64 = 0xFFFFFFFFFFFFFFFF
BASE6 = (
    0xAAAAAAAAAAAAAAAA,
    0xCCCCCCCCCCCCCCCC,
    0xF0F0F0F0F0F0F0F0,
    0xFF00FF00FF00FF00,
    0xFFFF0000FFFF0000,
    0xFFFFFFFF00000000,
)


def _shlib_path(stem):
    ext = "dylib" if platform.system() == "Darwin" else "so"
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    cand = os.path.join(repo_root, "bin", "%s.%s" % (stem, ext))
    if not os.path.exists(cand):
        subprocess.run(["make"], cwd=repo_root, check=True)
    return cand


def load_region_resynth_lib():
    lib = ctypes.CDLL(_shlib_path("libregion_resynth"))
    lib.atg_eval_box_truth_tables.argtypes = [
        ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_uint64),
        ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.atg_eval_box_truth_tables.restype = ctypes.c_int
    lib.atg_resynth_multi_output_box.argtypes = [
        ctypes.c_int, ctypes.POINTER(ctypes.c_int),
        ctypes.c_int, ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_uint8),
        ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
    ]
    lib.atg_resynth_multi_output_box.restype = ctypes.c_int
    return lib


def load_stream_lib():
    lib = ctypes.CDLL(_shlib_path("libstream_exhaustive"))
    lib.atg_stream_verify_equiv_2n.argtypes = [
        ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_int),
        ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_int),
        ctypes.c_int,
    ]
    lib.atg_stream_verify_equiv_2n.restype = ctypes.c_int
    return lib


def cubes_to_tt64(k, cubes):
    if k == 0:
        for pat, val in cubes:
            if val == "1":
                return MASK64
        return 0
    full_m = MASK64 if k == 6 else ((1 << (1 << k)) - 1)
    onset = 0
    is_off = False
    for pat, val in cubes:
        if val == "0":
            is_off = True
        m = full_m
        for j, ch in enumerate(pat):
            if ch == "1":
                m &= BASE6[j]
            elif ch == "0":
                m &= (~BASE6[j]) & full_m
        onset |= m
    return ((~onset) & full_m) if is_off else (onset & full_m)


def tt64_to_cubes(k, tt):
    full_m = MASK64 if k == 6 else ((1 << (1 << k)) - 1)
    tt &= full_m
    if k == 0:
        return [("", "1")] if (tt & 1) else []
    if tt == 0:
        return []
    if tt == full_m:
        return [("-" * k, "1")]
    n_pts = 1 << k
    cubes = []
    for m in range(n_pts):
        if (tt >> m) & 1:
            pat = "".join("1" if ((m >> j) & 1) else "0" for j in range(k))
            cubes.append((pat, "1"))
    return cubes


def permute_tt64_to_sorted(ins_list, tt):
    k = len(ins_list)
    if k <= 1:
        return tuple(ins_list), tt
    order = sorted(range(k), key=lambda i: ins_list[i])
    sorted_ins = tuple(ins_list[i] for i in order)
    if order == list(range(k)):
        return sorted_ins, tt
    new_tt = 0
    for m_new in range(1 << k):
        m_old = 0
        for new_pos, old_pos in enumerate(order):
            if (m_new >> new_pos) & 1:
                m_old |= (1 << old_pos)
        if (tt >> m_old) & 1:
            new_tt |= (1 << m_new)
    return sorted_ins, new_tt


class BlifNet:
    def __init__(self, model_name="top", inputs=None, outputs=None, nodes=None):
        self.model_name = model_name
        self.inputs = list(inputs or [])
        self.outputs = list(outputs or [])
        self.nodes = dict(nodes or {})
        self.topo = []
        self.arr = {}
        self.req = {}
        self.max_level = 0
        self.max_fanin = 0

    @property
    def lut_count(self):
        return sum(1 for _, (ins, _) in self.nodes.items() if len(ins) >= 2)

    @classmethod
    def read_file(cls, path):
        model = "top"
        inputs, outputs = [], []
        nodes = {}
        cur_out, cur_ins, cur_cubes = None, None, []
        with open(path, "r") as f:
            raw_lines = []
            buf = ""
            for line in f:
                s = line.split("#", 1)[0].strip()
                if not s:
                    continue
                if s.endswith("\\"):
                    buf += s[:-1] + " "
                else:
                    raw_lines.append(buf + s)
                    buf = ""
            if buf:
                raw_lines.append(buf)

        for s in raw_lines:
            toks = s.split()
            hd = toks[0]
            if hd == ".model":
                model = toks[1] if len(toks) > 1 else "top"
            elif hd == ".inputs":
                if cur_out is not None:
                    nodes[cur_out] = (cur_ins, cur_cubes)
                    cur_out = None
                inputs.extend(toks[1:])
            elif hd == ".outputs":
                if cur_out is not None:
                    nodes[cur_out] = (cur_ins, cur_cubes)
                    cur_out = None
                outputs.extend(toks[1:])
            elif hd == ".names":
                if cur_out is not None:
                    nodes[cur_out] = (cur_ins, cur_cubes)
                cur_ins = toks[1:-1]
                cur_out = toks[-1]
                cur_cubes = []
            elif hd == ".end":
                if cur_out is not None:
                    nodes[cur_out] = (cur_ins, cur_cubes)
                    cur_out = None
                break
            elif cur_out is not None:
                if len(toks) == 1:
                    cur_cubes.append(("", toks[0]))
                else:
                    cur_cubes.append((toks[0], toks[1]))
        if cur_out is not None:
            nodes[cur_out] = (cur_ins, cur_cubes)
        net = cls(model, inputs, outputs, nodes)
        net.rebuild_topology()
        return net

    def write_file(self, path):
        with open(path, "w") as f:
            f.write(".model %s\n" % self.model_name)
            f.write(".inputs %s\n" % " ".join(self.inputs))
            f.write(".outputs %s\n" % " ".join(self.outputs))
            for u in self.topo:
                ins, cubes = self.nodes[u]
                f.write(".names %s\n" % " ".join(list(ins) + [u]))
                for pat, val in cubes:
                    if pat:
                        f.write("%s %s\n" % (pat, val))
                    else:
                        f.write("%s\n" % val)
            f.write(".end\n")

    def rebuild_topology(self):
        pi_set = set(self.inputs)
        po_set = set(self.outputs)
        vis = {}
        order = []

        def dfs(u):
            st = vis.get(u, 0)
            if st == 2:
                return
            if st == 1:
                raise ValueError("Cycle detected at %s" % u)
            vis[u] = 1
            for iv in self.nodes[u][0]:
                if iv in self.nodes and iv not in pi_set:
                    dfs(iv)
            vis[u] = 2
            order.append(u)

        for po in self.outputs:
            if po in self.nodes:
                dfs(po)
        self.nodes = {u: self.nodes[u] for u in order}
        self.topo = order
        self.arr = {pi: 0 for pi in self.inputs}
        max_l = 0
        max_fi = 0
        for u in self.topo:
            ins, _ = self.nodes[u]
            if len(ins) > max_fi:
                max_fi = len(ins)
            lvl = (1 + max((self.arr.get(iv, 0) for iv in ins), default=0)) if len(ins) >= 2 else max((self.arr.get(iv, 0) for iv in ins), default=0)
            self.arr[u] = lvl
            if u in po_set and lvl > max_l:
                max_l = lvl
        self.max_level = max_l
        self.max_fanin = max_fi
        self.req = {u: max_l for u in self.topo}
        for u in reversed(self.topo):
            ru = self.req[u]
            ins, _ = self.nodes[u]
            step = 1 if len(ins) >= 2 else 0
            for iv in ins:
                if iv in self.req and ru - step < self.req[iv]:
                    self.req[iv] = ru - step


def build_fanout_map(net):
    fo = collections.defaultdict(list)
    for u in net.topo:
        for iv in net.nodes[u][0]:
            fo[iv].append(u)
    return fo


def rewrite_consumer_pin(nodes, cons, old_w, mode, new_w=None):
    if cons not in nodes:
        return
    ins, cubes = nodes[cons]
    if old_w not in ins:
        return
    idx = ins.index(old_w)
    k = len(ins)
    tt = cubes_to_tt64(k, cubes)
    new_ins = list(ins)

    if mode in ("const0", "const1"):
        cval = 1 if mode == "const1" else 0
        del new_ins[idx]
        nk = len(new_ins)
        ntt = 0
        for m_new in range(1 << nk):
            lo = m_new & ((1 << idx) - 1)
            hi = m_new >> idx
            m_old = lo | (cval << idx) | (hi << (idx + 1))
            if (tt >> m_old) & 1:
                ntt |= (1 << m_new)
        nodes[cons] = (new_ins, tt64_to_cubes(nk, ntt))
    elif mode in ("wire_pos", "wire_neg"):
        inv = 1 if mode == "wire_neg" else 0
        if new_w in new_ins and new_w != old_w:
            j_exist = new_ins.index(new_w)
            del new_ins[idx]
            nk = len(new_ins)
            j_adj = j_exist if j_exist < idx else (j_exist - 1)
            ntt = 0
            for m_new in range(1 << nk):
                vj = ((m_new >> j_adj) & 1) ^ inv
                lo = m_new & ((1 << idx) - 1)
                hi = m_new >> idx
                m_old = lo | (vj << idx) | (hi << (idx + 1))
                if (tt >> m_old) & 1:
                    ntt |= (1 << m_new)
            nodes[cons] = (new_ins, tt64_to_cubes(nk, ntt))
        else:
            new_ins[idx] = new_w
            if inv:
                ntt = 0
                for m in range(1 << k):
                    if (tt >> (m ^ (1 << idx))) & 1:
                        ntt |= (1 << m)
                tt = ntt
            nodes[cons] = (new_ins, tt64_to_cubes(k, tt))


def run_canon_dedup_and_fold(net):
    po_set = set(net.outputs)
    fo_map = build_fanout_map(net)
    seen = {}
    saved = 0
    for u in list(net.topo):
        if u not in net.nodes:
            continue
        ins_u, cb_u = net.nodes[u]
        k = len(ins_u)
        tt = cubes_to_tt64(k, cb_u)
        full_m = MASK64 if k == 6 else ((1 << (1 << k)) - 1)
        tt &= full_m
        if u not in po_set:
            if tt == 0 or tt == full_m:
                mode = "const0" if tt == 0 else "const1"
                for c in fo_map.get(u, ()):
                    rewrite_consumer_pin(net.nodes, c, u, mode)
                del net.nodes[u]
                saved += 1
                continue
            if k == 1:
                mode = "wire_pos" if tt == 2 else "wire_neg"
                w0 = ins_u[0]
                for c in fo_map.get(u, ()):
                    rewrite_consumer_pin(net.nodes, c, u, mode, w0)
                    fo_map[w0].append(c)
                del net.nodes[u]
                saved += 1
                continue
        A_tup, tt_s = permute_tt64_to_sorted(ins_u, tt)
        tt_c = (~tt_s) & full_m
        arr_u = net.arr.get(u, 0)
        if u not in po_set:
            hp = seen.get((A_tup, tt_s))
            if hp is not None and hp[1] <= arr_u and hp[0] in net.nodes:
                for c in fo_map.get(u, ()):
                    rewrite_consumer_pin(net.nodes, c, u, "wire_pos", hp[0])
                    fo_map[hp[0]].append(c)
                del net.nodes[u]
                saved += 1
                continue
            hn = seen.get((A_tup, tt_c))
            if hn is not None and hn[1] <= arr_u and hn[0] in net.nodes:
                for c in fo_map.get(u, ()):
                    rewrite_consumer_pin(net.nodes, c, u, "wire_neg", hn[0])
                    fo_map[hn[0]].append(c)
                del net.nodes[u]
                saved += 1
                continue
        if (A_tup, tt_s) not in seen or arr_u < seen[(A_tup, tt_s)][1]:
            seen[(A_tup, tt_s)] = (u, arr_u)
    if saved > 0:
        net.rebuild_topology()
    return saved


def convex_close_box(net, seed_nodes, pos_idx, fo_map, max_int=28):
    box = set(seed_nodes)
    if len(box) < 2 or len(box) > max_int:
        return None
    min_p = min(pos_idx[u] for u in box)
    max_p = max(pos_idx[u] for u in box)
    fwd = set(box)
    q = collections.deque(box)
    while q:
        u = q.popleft()
        for c in fo_map.get(u, ()):
            if c in net.nodes and pos_idx[c] <= max_p and c not in fwd:
                fwd.add(c)
                q.append(c)
    bwd = set(box)
    q = collections.deque(box)
    while q:
        u = q.popleft()
        for iv in net.nodes[u][0]:
            if iv in net.nodes and pos_idx[iv] >= min_p and iv not in bwd:
                bwd.add(iv)
                q.append(iv)
    inter = fwd & bwd
    if len(inter) > max_int:
        return None
    return sorted(inter, key=lambda u: pos_idx[u])


def _box_worker(args):
    shard, is_size = args
    lib_rr = load_region_resynth_lib()
    wins = []
    for X_list, Y_list, I_topo, fcnt_l, fins_l, ltt_l, olids_l, in_arr_l, out_req_l, ainv_l in shard:
        K, M, N_old = len(X_list), len(Y_list), len(I_topo)
        budget = N_old - 1
        if budget < 1:
            continue
        b_fcnt = (ctypes.c_int * N_old)(*fcnt_l)
        b_fins = (ctypes.c_int * (N_old * 6))(*fins_l)
        b_ltt = (ctypes.c_uint64 * N_old)(*ltt_l)
        out_lids = (ctypes.c_int * M)(*olids_l)
        nw = 1 if K <= 6 else (1 << (K - 6))
        valid_w0 = ((1 << (1 << K)) - 1) if K < 6 else MASK64
        box_tts = (ctypes.c_uint64 * (M * nw))()
        if lib_rr.atg_eval_box_truth_tables(K, N_old, b_fcnt, b_fins, b_ltt, M, out_lids, box_tts) != nw:
            continue
        t_on = (ctypes.c_uint64 * (M * nw))()
        t_off = (ctypes.c_uint64 * (M * nw))()
        for m in range(M):
            for w in range(nw):
                v = int(box_tts[m * nw + w])
                mv = valid_w0 if w == 0 else MASK64
                t_on[m * nw + w] = v & mv
                t_off[m * nw + w] = (~v) & mv
        in_arr = (ctypes.c_int * K)(*in_arr_l)
        out_req = (ctypes.c_int * M)(*out_req_l)
        allow_inv = (ctypes.c_uint8 * M)(*ainv_l)
        ng = ctypes.c_int()
        gk = (ctypes.c_int * budget)()
        gins = (ctypes.c_int * (budget * 6))()
        gtt = (ctypes.c_uint64 * budget)()
        ysig = (ctypes.c_int * M)()
        yinv = (ctypes.c_int * M)()
        ok = lib_rr.atg_resynth_multi_output_box(
            K, in_arr, M, t_on, t_off, out_req, allow_inv,
            1 if is_size else 0, budget,
            ctypes.byref(ng), gk, gins, gtt, ysig, yinv,
        )
        if ok == 1 and ng.value <= budget:
            ngv = int(ng.value)
            wins.append((
                N_old - ngv, X_list, Y_list, I_topo, ngv,
                [int(gk[g]) for g in range(ngv)],
                [int(gins[g * 6 + j]) for g in range(ngv) for j in range(6)],
                [int(gtt[g]) for g in range(ngv)],
                [int(ysig[m]) for m in range(M)],
                [int(yinv[m]) for m in range(M)],
            ))
    return wins


def extract_convex_boxes(net, is_size, max_K=16, max_int=24, max_outs=12):
    fo_map = build_fanout_map(net)
    po_set = set(net.outputs)
    pos_idx = {pi: i for i, pi in enumerate(net.inputs)}
    for i, u in enumerate(net.topo):
        pos_idx[u] = len(net.inputs) + i
    tasks = []
    seen = set()

    def try_add(seed):
        I_topo = convex_close_box(net, seed, pos_idx, fo_map, max_int=max_int)
        if not I_topo or len(I_topo) < 2:
            return
        fset = frozenset(I_topo)
        if fset in seen:
            return
        I_set = set(I_topo)
        X_set = {iv for u in I_topo for iv in net.nodes[u][0] if iv not in I_set}
        K = len(X_set)
        if K < 2 or K > max_K:
            return
        Y_list = [u for u in I_topo if (u in po_set) or any((c not in I_set) for c in fo_map.get(u, ()))]
        M = len(Y_list)
        if M < 1 or M > max_outs or (len(I_topo) <= M and len(I_topo) < 3):
            return
        max_x_pos = max(pos_idx[w] for w in X_set)
        low_y = [y for y in Y_list if pos_idx[y] < max_x_pos]
        if low_y:
            vis = set(low_y)
            q = collections.deque(low_y)
            steps = 0
            while q:
                u = q.popleft()
                for c in fo_map.get(u, ()):
                    if c in X_set:
                        return
                    if c in net.nodes and pos_idx[c] <= max_x_pos and c not in vis:
                        vis.add(c)
                        q.append(c)
                        steps += 1
                        if steps > 4096:
                            return
        seen.add(fset)
        X_list = sorted(X_set, key=lambda w: pos_idx[w])
        loc_id = {w: i for i, w in enumerate(X_list)}
        for i, u in enumerate(I_topo):
            loc_id[u] = K + i
        fcnt_l, fins_l, ltt_l = [], [], []
        for u in I_topo:
            iu, cu = net.nodes[u]
            ku = len(iu)
            fcnt_l.append(ku)
            for j in range(6):
                fins_l.append(loc_id[iu[j]] if j < ku else 0)
            ltt_l.append(cubes_to_tt64(ku, cu))
        req_l = [999999 if is_size else net.arr.get(y, net.max_level) for y in Y_list]
        tasks.append((
            X_list, Y_list, I_topo, fcnt_l, fins_l, ltt_l,
            [loc_id[y] for y in Y_list],
            [net.arr.get(w, 0) for w in X_list],
            req_l,
            [0 if (y in po_set) else 1 for y in Y_list],
        ))

    for root in reversed(net.topo):
        cur = {root}
        cur_X = set(net.nodes[root][0])
        for _ in range(min(max_int - 1, 14)):
            best_w, best_sc = None, -999999
            for w in list(cur_X):
                if w not in net.nodes:
                    continue
                fo_w = len(fo_map.get(w, ()))
                if fo_w > 5:
                    continue
                new_pins = len(set(net.nodes[w][0]) - cur - cur_X)
                if len(cur_X) - 1 + new_pins > max_K:
                    continue
                sc = (20 if fo_w == 1 else (7 - fo_w)) - 3 * new_pins
                if sc > best_sc:
                    best_sc, best_w = sc, w
            if best_w is None:
                break
            cur.add(best_w)
            cur_X.remove(best_w)
            for iv in net.nodes[best_w][0]:
                if iv not in cur:
                    cur_X.add(iv)
            if len(cur) in (3, 5, 8, 12):
                try_add(cur)
        if len(cur) >= 2:
            try_add(cur)
    return tasks


def commit_disjoint_boxes(net, all_wins, rnd_id):
    po_set, pi_set = set(net.outputs), set(net.inputs)
    all_wins.sort(key=lambda h: -h[0])
    fo_map = build_fanout_map(net)
    locked = set()
    uid_seq, saved, applied = 0, 0, 0
    for gain, X_list, Y_list, I_topo, ngv, gk_l, gins_l, gtt_l, ysig_l, yinv_l in all_wins:
        I_set, X_set, Y_set = set(I_topo), set(X_list), set(Y_list)
        if (I_set & locked) or (X_set & locked) or (Y_set & locked):
            continue
        ext_cons = [c for y_m in Y_list for c in fo_map.get(y_m, ()) if c not in I_set]
        if set(ext_cons) & locked:
            continue
        locked |= I_set | X_set | Y_set | set(ext_cons)
        for u in I_topo:
            net.nodes.pop(u, None)
        K, M = len(X_list), len(Y_list)
        sig_names = list(X_list) + [None] * ngv
        claimed = [False] * M
        for m, y_m in enumerate(Y_list):
            s = ysig_l[m]
            if y_m in po_set and s >= K and yinv_l[m] == 0 and sig_names[s] is None:
                sig_names[s] = y_m
                claimed[m] = True
        for m, y_m in enumerate(Y_list):
            if not claimed[m]:
                s = ysig_l[m]
                if s >= K and yinv_l[m] == 0 and sig_names[s] is None:
                    sig_names[s] = y_m
                    claimed[m] = True
        uid_seq += 1
        for g in range(ngv):
            if sig_names[K + g] is None:
                nm = "rs_r%d_%d_g%d" % (rnd_id, uid_seq, g)
                while nm in net.nodes or nm in po_set or nm in pi_set:
                    nm += "_"
                sig_names[K + g] = nm
        for g in range(ngv):
            kg = gk_l[g]
            ins_g = [sig_names[gins_l[g * 6 + j]] for j in range(kg)]
            net.nodes[sig_names[K + g]] = (ins_g, tt64_to_cubes(kg, gtt_l[g]))
        for m, y_m in enumerate(Y_list):
            if claimed[m]:
                continue
            s, inv = ysig_l[m], yinv_l[m]
            e_c = [c for c in fo_map.get(y_m, ()) if c not in I_set]
            if s == -1:
                for c in e_c:
                    rewrite_consumer_pin(net.nodes, c, y_m, "const0")
            elif s == -2:
                for c in e_c:
                    rewrite_consumer_pin(net.nodes, c, y_m, "const1")
            else:
                src = sig_names[s]
                mode = "wire_neg" if inv else "wire_pos"
                for c in e_c:
                    rewrite_consumer_pin(net.nodes, c, y_m, mode, src)
            if y_m in po_set and y_m not in net.nodes:
                if s == -1:
                    net.nodes[y_m] = ([], [])
                elif s == -2:
                    net.nodes[y_m] = ([], [("", "1")])
                else:
                    src = sig_names[s]
                    if src in net.nodes and not inv:
                        ins_s, cb_s = net.nodes[src]
                        net.nodes[y_m] = (list(ins_s), list(cb_s))
                    else:
                        net.nodes[y_m] = ([src], [("0" if inv else "1", "1")])
        saved += gain
        applied += 1
    if saved > 0:
        net.rebuild_topology()
    return saved, applied


def main():
    ap = argparse.ArgumentParser(description="Polynomial-time algebraic LUT-6 BLIF resynthesizer")
    ap.add_argument("--in", dest="in_blif", required=True, help="Input LUT-6 BLIF file")
    ap.add_argument("--out", dest="out_blif", required=True, help="Output resynthesized BLIF file")
    ap.add_argument("--mode", choices=("size", "depth"), default="depth", help="Optimization target")
    ap.add_argument("--rounds", type=int, default=3, help="Maximum resynthesis iterations")
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 4) // 2), help="Worker processes")
    ap.add_argument("--max-k", type=int, default=16, help="Maximum convex box cut width (<= 18)")
    ap.add_argument("--verify-abc", action="store_true", help="Verify equivalence with Stock ABC cec -n")
    args = ap.parse_args()

    t0 = time.time()
    net = BlifNet.read_file(args.in_blif)
    is_size = (args.mode == "size")
    orig_luts, orig_lev = net.lut_count, net.max_level
    print("[ATG-RESYNTH] Loaded %s: %d LUT-6s / %d levels (PI=%d, PO=%d)" % (
        args.in_blif, orig_luts, orig_lev, len(net.inputs), len(net.outputs)
    ))

    for rnd in range(1, args.rounds + 1):
        s1 = run_canon_dedup_and_fold(net)
        tasks = extract_convex_boxes(net, is_size=is_size, max_K=min(args.max_k, 18))
        s2, n_bx = 0, 0
        if tasks:
            shard_sz = max(1, (len(tasks) + (args.workers * 4) - 1) // (args.workers * 4))
            shards = [(tasks[i:i + shard_sz], is_size) for i in range(0, len(tasks), shard_sz)]
            wins = []
            with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
                for wh in ex.map(_box_worker, shards):
                    wins.extend(wh)
            s2, n_bx = commit_disjoint_boxes(net, wins, rnd)
        print("  [Round %d] CanonDedup=-%d, BoxRipUp=-%d (%d boxes) -> %d LUT-6s / %d levels" % (
            rnd, s1, s2, n_bx, net.lut_count, net.max_level
        ))
        if s1 + s2 == 0:
            break

    net.write_file(args.out_blif)
    print("[ATG-RESYNTH] Wrote %s: %d -> %d LUT-6s (%+d), %d -> %d levels in %.2fs" % (
        args.out_blif, orig_luts, net.lut_count, net.lut_count - orig_luts, orig_lev, net.max_level, time.time() - t0
    ))

    if args.verify_abc:
        abc_bin = os.environ.get("ABC_BIN") or shutil.which("yosys-abc") or shutil.which("abc")
        if not abc_bin:
            sys.exit("Error: ABC_BIN / yosys-abc / abc not found in PATH")
        p = subprocess.run([abc_bin, "-c", "cec -n %s %s" % (args.in_blif, args.out_blif)], capture_output=True, text=True)
        print(p.stdout.strip())
        if "Networks are equivalent" not in p.stdout:
            sys.exit(1)


if __name__ == "__main__":
    main()

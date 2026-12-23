#!/usr/bin/env python3
"""
ATG 2-Adic Multi-Output Window Rewriter for the EPFL Combinational Benchmark Suite
==================================================================================
Head-to-head benchmark testing ATG-augmented 2-adic synthesis against converged
Berkeley ABC (`resyn2; resyn2rs; compress2rs; dc2`) on the official EPFL
Combinational Benchmark Suite (`lsils/benchmarks`).
"""
import collections
import concurrent.futures
import glob
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ABC      = shutil.which("yosys-abc") or os.path.expanduser("~/oss-cad-suite/bin/yosys-abc")
YOSYS    = shutil.which("yosys") or os.path.expanduser("~/oss-cad-suite/bin/yosys")
BITWUZLA = shutil.which("bitwuzla") or os.path.expanduser("~/oss-cad-suite/bin/bitwuzla")
EPFL_DIR = os.environ.get("EPFL_DIR", "./epfl_benchmarks")

RESYN2 = "balance; rewrite; refactor; balance; rewrite; rewrite -z; balance; refactor -z; rewrite -z; balance"
RESYN2RS = (
    "balance; resub -K 6; rewrite; resub -K 6 -N 2; refactor; resub -K 8; balance; "
    "resub -K 8 -N 2; rewrite; resub -K 10; rewrite -z; resub -K 10 -N 2; balance; "
    "resub -K 12; refactor -z; resub -K 12 -N 2; rewrite -z; balance"
)
COMPRESS2RS = (
    "balance -l; resub -K 6 -l; rewrite -l; resub -K 6 -N 2 -l; refactor -l; resub -K 8 -l; balance -l; "
    "resub -K 8 -N 2 -l; rewrite -l; resub -K 10 -l; rewrite -z -l; resub -K 10 -N 2 -l; balance -l; "
    "resub -K 12 -l; refactor -z -l; resub -K 12 -N 2 -l; rewrite -z -l; balance -l"
)


# ============================================================================
# 1. Exact Binary AIGER (`.aig`) Reader, Splicer & Writer
# ============================================================================
def _read_varint(buf, pos):
    x, shift = 0, 0
    while True:
        b = buf[pos]
        pos += 1
        x |= (b & 0x7F) << shift
        if not (b & 0x80):
            return x, pos
        shift += 7


def _write_varint(out_bytes, x):
    while x & ~0x7F:
        out_bytes.append((x & 0x7F) | 0x80)
        x >>= 7
    out_bytes.append(x & 0x7F)


class AIG:
    def __init__(self, n_pis, po_lits, gates, sym_tail=b""):
        self.n_pis = n_pis
        self.po_lits = list(po_lits)
        self.gates = dict(gates)
        self.sym_tail = sym_tail

    @staticmethod
    def read_binary_aig(path):
        with open(path, "rb") as f:
            raw = f.read()
        nl = raw.index(b"\n")
        hdr = raw[:nl].decode("ascii").strip().split()
        assert hdr[0] == "aig", f"Expected binary 'aig', got {hdr[0]}"
        M, I, L, O, A = map(int, hdr[1:6])
        assert L == 0, "Only combinational AIGs (L=0) supported"
        pos = nl + 1
        po_lits = []
        for _ in range(O):
            nl2 = raw.index(b"\n", pos)
            po_lits.append(int(raw[pos:nl2].decode("ascii").strip()))
            pos = nl2 + 1
        gates = {}
        for idx in range(A):
            lhs = 2 * (I + 1 + idx)
            d0, pos = _read_varint(raw, pos)
            d1, pos = _read_varint(raw, pos)
            rhs0 = lhs - d0
            rhs1 = rhs0 - d1
            gates[I + 1 + idx] = (rhs0, rhs1)
        sym_tail = raw[pos:]
        return AIG(I, po_lits, gates, sym_tail)

    def write_binary_aig(self, path):
        memo_var = {0: 0}
        for pi in range(1, self.n_pis + 1):
            memo_var[pi] = 2 * pi

        new_gates = []
        strash_tbl = {}
        visiting = set()

        def eval_lit(old_lit):
            ov = old_lit >> 1
            oc = old_lit & 1
            if ov in memo_var:
                return memo_var[ov] ^ oc
            if ov in visiting:
                raise ValueError(f"Cycle detected at var {ov}")
            visiting.add(ov)
            l0, l1 = self.gates[ov]
            nl0 = eval_lit(l0)
            nl1 = eval_lit(l1)
            visiting.remove(ov)
            if nl0 == 0 or nl1 == 0:
                res = 0
            elif nl0 == 1:
                res = nl1
            elif nl1 == 1:
                res = nl0
            elif nl0 == nl1:
                res = nl0
            elif nl0 == (nl1 ^ 1):
                res = 0
            else:
                if nl0 < nl1:
                    nl0, nl1 = nl1, nl0
                key = (nl0, nl1)
                if key in strash_tbl:
                    res = strash_tbl[key]
                else:
                    new_v = self.n_pis + 1 + len(new_gates)
                    new_gates.append((nl0, nl1))
                    res = 2 * new_v
                    strash_tbl[key] = res
            memo_var[ov] = res
            return res ^ oc

        new_pos = [eval_lit(pl) for pl in self.po_lits]
        A_new = len(new_gates)
        M_new = self.n_pis + A_new
        out = bytearray()
        out.extend(f"aig {M_new} {self.n_pis} 0 {len(new_pos)} {A_new}\n".encode("ascii"))
        for pl in new_pos:
            out.extend(f"{pl}\n".encode("ascii"))
        for idx, (r0, r1) in enumerate(new_gates):
            lhs = 2 * (self.n_pis + 1 + idx)
            assert lhs > r0 >= r1 >= 2
            _write_varint(out, lhs - r0)
            _write_varint(out, r0 - r1)
        if self.sym_tail:
            out.extend(self.sym_tail)
        with open(path, "wb") as f:
            f.write(out)
        return A_new

    def topo_order(self):
        visited = set()
        order = []

        def dfs(v):
            if v <= self.n_pis or v in visited or v not in self.gates:
                return
            visited.add(v)
            l0, l1 = self.gates[v]
            dfs(l0 >> 1)
            dfs(l1 >> 1)
            order.append(v)

        for pl in self.po_lits:
            dfs(pl >> 1)
        return order


# ============================================================================
# 2. ABC Wrapper Utilities
# ============================================================================
def run_abc(cmd_str):
    p = subprocess.run([ABC, "-c", cmd_str], capture_output=True, text=True)
    return p.stdout + "\n" + p.stderr


def get_aig_metrics(aig_path):
    out = run_abc(f"read {aig_path}; print_stats")
    m_and = re.search(r"\band\s*=\s*(\d+)", out)
    m_lev = re.search(r"\blev\s*=\s*(\d+)", out)
    return (int(m_and.group(1)) if m_and else -1), (int(m_lev.group(1)) if m_lev else -1)


def get_lut6_metrics(aig_path):
    out = run_abc(f"read {aig_path}; strash; &get -n; &dch; &if -a -K 6; &mfs; &put; lutpack; print_stats")
    m_nd = re.findall(r"\bnd\s*=\s*(\d+)", out)
    m_lv = re.findall(r"\blev\s*=\s*(\d+)", out)
    if not m_nd:
        out = run_abc(f"read {aig_path}; strash; if -a -K 6; mfs2; lutpack; print_stats")
        m_nd = re.findall(r"\bnd\s*=\s*(\d+)", out)
        m_lv = re.findall(r"\blev\s*=\s*(\d+)", out)
    return (int(m_nd[-1]) if m_nd else -1), (int(m_lv[-1]) if m_lv else -1)


def verify_cec(orig_path, cand_path):
    out = run_abc(f"cec {orig_path} {cand_path}")
    return "Networks are equivalent" in out


def abc_converge_baseline(in_aig, out_aig):
    """
    Runs ABC's full built-in heavy optimization flow (`RESYN2; RESYN2RS; COMPRESS2RS; dc2`)
    repeatedly until AND-count stops improving!
    """
    shutil.copyfile(in_aig, out_aig)
    best_g, best_l = get_aig_metrics(out_aig)
    tmp = out_aig + ".step.aig"
    for _ in range(6):
        script = f"read {out_aig}; strash; {RESYN2}; {RESYN2RS}; {COMPRESS2RS}; dc2; {COMPRESS2RS}; write_aiger -s {tmp}"
        run_abc(script)
        if os.path.exists(tmp):
            g, l = get_aig_metrics(tmp)
            if 0 <= g < best_g or (g == best_g and 0 < l < best_l):
                shutil.move(tmp, out_aig)
                best_g, best_l = g, l
            else:
                os.remove(tmp)
                break
        else:
            break
    return best_g, best_l


# ============================================================================
# 3. Localized Multi-Output MFFC Window Extractor
# ============================================================================
def compute_localized_cone_and_mffc(aig, fanout_cnt, pos_idx, leaves_set, roots_list):
    """
    Walks backward from `roots_list` stopping at `leaves_set`.
    Returns `(owned_count, cone_topo)` or `(0, None)` if any path escapes `leaves_set` to another PI!
    """
    visited = set()
    cone = []
    valid = True

    def dfs(v):
        nonlocal valid
        if not valid or v == 0 or v in leaves_set or v in visited:
            return
        if v <= aig.n_pis or v not in aig.gates:
            # Escaped leaves_set to an unincluded PI!
            valid = False
            return
        visited.add(v)
        l0, l1 = aig.gates[v]
        dfs(l0 >> 1)
        dfs(l1 >> 1)
        cone.append(v)

    for rv in roots_list:
        if rv in leaves_set or rv <= aig.n_pis:
            return 0, None
        dfs(rv)
        if not valid:
            return 0, None

    if not cone:
        return 0, None

    # Sort cone topologically
    cone.sort(key=lambda v: pos_idx[v])

    # Exact MFFC ownership count when `roots_list` are replaced:
    # A node v in `cone` is deleted if v in roots_list (provided v doesn't feed ANOTHER root? Wait:
    # even if r_0 feeds r_1, replacing BOTH r_0 and r_1 redirects ALL external & internal consumers of r_0 and r_1
    # to the new subcircuit outputs, so BOTH r_0 and r_1 ARE deleted!), AND any non-root node u in `cone` is deleted
    # iff ALL of u's fanouts in the entire AIG lie inside `owned`!
    ref_rem = {v: fanout_cnt[v] for v in cone}
    owned = set(roots_list)
    for v in reversed(cone):
        if v in owned:
            l0, l1 = aig.gates[v]
            for u in (l0 >> 1, l1 >> 1):
                if u in ref_rem:
                    ref_rem[u] -= 1
                    if ref_rem[u] == 0:
                        owned.add(u)
    return len(owned), cone


def extract_multi_output_windows(aig, k_max=5, max_cuts_per_node=10, min_owned=5):
    order = aig.topo_order()
    pos_idx = {v: idx for idx, v in enumerate(order)}

    fanout_cnt = collections.Counter()
    for v in order:
        l0, l1 = aig.gates[v]
        fanout_cnt[l0 >> 1] += 1
        fanout_cnt[l1 >> 1] += 1
    for pl in aig.po_lits:
        fanout_cnt[pl >> 1] += 1

    # Bottom-up k-feasible cut enumeration
    cuts = {0: [frozenset()]}
    for pi in range(1, aig.n_pis + 1):
        cuts[pi] = [frozenset([pi])]
    for v in order:
        u0, u1 = aig.gates[v][0] >> 1, aig.gates[v][1] >> 1
        c0 = cuts.get(u0, [frozenset([u0])])
        c1 = cuts.get(u1, [frozenset([u1])])
        merged = set()
        for a in c0:
            for b in c1:
                u = a | b
                if len(u) <= k_max:
                    merged.add(u)
        sc = sorted(merged, key=len)[:max_cuts_per_node]
        sc.append(frozenset([v]))
        cuts[v] = sc

    # Group nodes by exact cut L (3 <= |L| <= k_max)
    cut_to_nodes = collections.defaultdict(list)
    node_nontriv_cuts = collections.defaultdict(list)
    for v in order:
        for c in cuts[v]:
            if 3 <= len(c) <= k_max and v not in c:
                cut_to_nodes[c].append(v)
                node_nontriv_cuts[v].append(c)

    windows = []
    seen_sig = set()

    def try_add_window(L_fset, roots_cand):
        if not (3 <= len(L_fset) <= k_max) or not (2 <= len(roots_cand) <= 5):
            return
        r_tup = tuple(sorted(set(roots_cand)))
        if not (2 <= len(r_tup) <= 5) or any(rv in L_fset for rv in r_tup):
            return
        sig = (L_fset, r_tup)
        if sig in seen_sig:
            return
        seen_sig.add(sig)
        owned_cnt, cone = compute_localized_cone_and_mffc(aig, fanout_cnt, pos_idx, L_fset, r_tup)
        if owned_cnt >= min_owned and cone is not None:
            windows.append((owned_cnt, sorted(L_fset), list(r_tup), cone))

    # Source 1: Nodes sharing the EXACT same cut L!
    for c, vs in cut_to_nodes.items():
        if len(vs) >= 2:
            # Prefer nodes with external fanout > 1 or POs, deepest first
            vs_sorted = sorted(vs, key=lambda v: (fanout_cnt[v] > 1, pos_idx[v]), reverse=True)
            for r_sz in (2, 3, 4):
                if len(vs_sorted) >= r_sz:
                    try_add_window(c, vs_sorted[:r_sz])

    # Source 2: Pairs/triples of Cuts sharing >= 2 leaves whose union <= k_max!
    by_pair = collections.defaultdict(list)
    for c, vs in cut_to_nodes.items():
        c_list = sorted(c)
        best_v = max(vs, key=lambda v: pos_idx[v])
        for i in range(len(c_list)):
            for j in range(i + 1, len(c_list)):
                if len(by_pair[(c_list[i], c_list[j])]) < 24:
                    by_pair[(c_list[i], c_list[j])].append((c, best_v))

    for pair_key, cv_list in by_pair.items():
        n_cv = len(cv_list)
        for i in range(n_cv):
            c1, v1 = cv_list[i]
            for j in range(i + 1, min(i + 10, n_cv)):
                c2, v2 = cv_list[j]
                if v1 == v2:
                    continue
                u12 = c1 | c2
                if len(u12) <= k_max:
                    try_add_window(u12, [v1, v2])
                    # Try adding a 3rd sibling!
                    for m in range(j + 1, min(j + 6, n_cv)):
                        c3, v3 = cv_list[m]
                        if v3 != v1 and v3 != v2 and len(u12 | c3) <= k_max:
                            try_add_window(u12 | c3, [v1, v2, v3])

    windows.sort(key=lambda x: (-x[0], len(x[1]), -len(x[2])))
    return windows


def simulate_window_tt(aig, leaves, roots, cone_topo):
    k = len(leaves)
    n_rows = 1 << k
    mask = (1 << n_rows) - 1
    tt = {0: 0}
    for i, lf in enumerate(leaves):
        m = 0
        for r in range(n_rows):
            if (r >> i) & 1:
                m |= (1 << r)
        tt[lf] = m
    for v in cone_topo:
        l0, l1 = aig.gates[v]
        t0 = tt[l0 >> 1] ^ (mask if (l0 & 1) else 0)
        t1 = tt[l1 >> 1] ^ (mask if (l1 & 1) else 0)
        tt[v] = (t0 & t1) & mask
    return [tt[rv] for rv in roots]


# ============================================================================
# 4. Fast ATG 2-Adic Window Synthesizer + Yosys/ABC Sub-AIG Lowering
# ============================================================================
def run_smt_fast(smt_text, timeout_s=1.2):
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as tf:
        sp = tf.name
        tf.write(smt_text)
    try:
        pr = subprocess.run([BITWUZLA, sp], capture_output=True, text=True, timeout=timeout_s)
        out = pr.stdout.strip()
        st = out.splitlines()[0].strip() if out else "unknown"
    except subprocess.TimeoutExpired:
        out, st = "", "timeout"
    finally:
        if os.path.exists(sp):
            os.remove(sp)
    return st, out


def verilog_to_subaig(vlog_src):
    with tempfile.NamedTemporaryFile("w", suffix=".v", delete=False) as vf:
        vp = vf.name
        vf.write(vlog_src + "\n")
    ap1 = vp + ".raw.aig"
    ap2 = vp + ".opt.aig"
    try:
        subprocess.run(
            [YOSYS, "-q", "-p", f"read_verilog {vp}; synth -flatten; aigmap; write_aiger -symbols {ap1}"],
            check=True, capture_output=True,
        )
        run_abc(f"read {ap1}; strash; dc2; {COMPRESS2RS}; dc2; write_aiger -s {ap2}")
        sub = AIG.read_binary_aig(ap2 if os.path.exists(ap2) else ap1)
    finally:
        for p in (vp, ap1, ap2):
            if os.path.exists(p):
                os.remove(p)
    return sub


def synth_window_2adic(k_in, r_out, target_tts, max_allowed_gates):
    n_rows = 1 << k_in
    best_sub = None
    best_tag = None
    best_cnt = max_allowed_gates

    # Template 0: q=1 (Z/2Z Shared-AND Bilinear XAG Core, m in {2, 3, 4} shared ANDs + free XORs!)
    for m_ands in [2, 3]:
        lines = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
        vnames = []
        for s in range(m_ands):
            for side in ["A", "B"]:
                for i in range(k_in + 1):
                    vn = f"{side}_{s}_{i}"; vnames.append(vn)
                    lines.append(f"(declare-const {vn} (_ BitVec 1))")
        for j in range(r_out):
            vn0 = f"C0_{j}"; vnames.append(vn0)
            lines.append(f"(declare-const {vn0} (_ BitVec 1))")
            for i in range(k_in):
                vn = f"D_{j}_{i}"; vnames.append(vn)
                lines.append(f"(declare-const {vn} (_ BitVec 1))")
            for s in range(m_ands):
                vn = f"G_{j}_{s}"; vnames.append(vn)
                lines.append(f"(declare-const {vn} (_ BitVec 1))")
        for r in range(n_rows):
            for s in range(m_ands):
                la = [f"A_{s}_{k_in}"] + [f"A_{s}_{i}" for i in range(k_in) if (r >> i) & 1]
                lb = [f"B_{s}_{k_in}"] + [f"B_{s}_{i}" for i in range(k_in) if (r >> i) & 1]
                ea = la[0]
                for t in la[1:]: ea = f"(bvxor {ea} {t})"
                eb = lb[0]
                for t in lb[1:]: eb = f"(bvxor {eb} {t})"
                lines.append(f"(define-fun P_{r}_{s} () (_ BitVec 1) (bvand {ea} {eb}))")
            for j in range(r_out):
                yb = (target_tts[j] >> r) & 1
                ts = [f"C0_{j}"] + [f"D_{j}_{i}" for i in range(k_in) if (r >> i) & 1] + [f"(bvand G_{j}_{s} P_{r}_{s})" for s in range(m_ands)]
                e = ts[0]
                for t in ts[1:]: e = f"(bvxor {e} {t})"
                lines.append(f"(assert (= {e} #b{yb}))")
        lines += ["(check-sat)", "(get-value (" + " ".join(vnames) + "))"]
        st, out = run_smt_fast("\n".join(lines) + "\n", timeout_s=0.4)
        if st == "sat":
            vm = {mm.group(1): int(mm.group(2)[2:], 2) for mm in re.finditer(r"\(([A-Za-z0-9_]+)\s+(#b[01]+)\)", out)}
            in_ports = ", ".join(f"input x{i}" for i in range(k_in))
            out_ports = ", ".join(f"output y{j}" for j in range(r_out))
            vlog = [f"module win({in_ports}, {out_ports});"]
            for s in range(m_ands):
                la_t = [f"1'b{vm[f'A_{s}_{k_in}']}"] + [f"x{i}" for i in range(k_in) if vm[f"A_{s}_{i}"]]
                lb_t = [f"1'b{vm[f'B_{s}_{k_in}']}"] + [f"x{i}" for i in range(k_in) if vm[f"B_{s}_{i}"]]
                vlog.append(f"  wire p_{s} = ({' ^ '.join(la_t)}) & ({' ^ '.join(lb_t)});")
            for j in range(r_out):
                yt = [f"1'b{vm[f'C0_{j}']}"] + [f"x{i}" for i in range(k_in) if vm[f"D_{j}_{i}"]] + [f"p_{s}" for s in range(m_ands) if vm[f"G_{j}_{s}"]]
                vlog.append(f"  assign y{j} = {' ^ '.join(yt)};")
            vlog.append("endmodule")
            sub = verilog_to_subaig("\n".join(vlog))
            if len(sub.gates) <= best_cnt:
                best_cnt = len(sub.gates)
                best_sub = sub
                best_tag = f"Z2_m{m_ands}"
            break

    # Template 1: Direct Multi-Bit Arithmetic Bit-Plane Core (shared Z/2^W Z accumulator + optional product)
    if r_out <= 4:
        W = max(r_out, 3)
        for m_prods in [0, 1]:
            lines = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
            vnames = ["C0"]
            lines.append(f"(declare-const C0 (_ BitVec {W}))")
            for i in range(k_in):
                vn = f"D_{i}"; vnames.append(vn)
                lines.append(f"(declare-const {vn} (_ BitVec {W}))")
            for s in range(m_prods):
                for side in ["A", "B"]:
                    for i in range(k_in + 1):
                        vn = f"{side}_{s}_{i}"; vnames.append(vn)
                        lines.append(f"(declare-const {vn} (_ BitVec {W}))")
                vn = f"G_{s}"; vnames.append(vn)
                lines.append(f"(declare-const {vn} (_ BitVec {W}))")
            for j in range(r_out):
                vn = f"INV_{j}"; vnames.append(vn)
                lines.append(f"(declare-const {vn} (_ BitVec 1))")
                oh = []
                for b in range(W):
                    vnb = f"SEL_{j}_{b}"; vnames.append(vnb); oh.append(vnb)
                    lines.append(f"(declare-const {vnb} Bool)")
                lines.append("(assert (or " + " ".join(oh) + "))")
                for b1 in range(W):
                    for b2 in range(b1 + 1, W):
                        lines.append(f"(assert (not (and SEL_{j}_{b1} SEL_{j}_{b2})))")

            for r in range(n_rows):
                p_terms = []
                for s in range(m_prods):
                    la = [f"A_{s}_{k_in}"] + [f"A_{s}_{i}" for i in range(k_in) if (r >> i) & 1]
                    lb = [f"B_{s}_{k_in}"] + [f"B_{s}_{i}" for i in range(k_in) if (r >> i) & 1]
                    ea = la[0]
                    for t in la[1:]: ea = f"(bvadd {ea} {t})"
                    eb = lb[0]
                    for t in lb[1:]: eb = f"(bvadd {eb} {t})"
                    p_terms.append(f"(bvmul G_{s} (bvmul {ea} {eb}))")
                ts = ["C0"] + [f"D_{i}" for i in range(k_in) if (r >> i) & 1] + p_terms
                acc = ts[0]
                for t in ts[1:]: acc = f"(bvadd {acc} {t})"
                lines.append(f"(define-fun ACC_{r} () (_ BitVec {W}) {acc})")
                for j in range(r_out):
                    yb = (target_tts[j] >> r) & 1
                    bit_e = f"((_ extract 0 0) ACC_{r})"
                    for b in range(1, W):
                        bit_e = f"(ite SEL_{j}_{b} ((_ extract {b} {b}) ACC_{r}) {bit_e})"
                    lines.append(f"(assert (= (bvxor INV_{j} {bit_e}) #b{yb}))")
            lines += ["(check-sat)", "(get-value (" + " ".join(vnames) + "))"]
            st, out = run_smt_fast("\n".join(lines) + "\n", timeout_s=0.6)
            if st == "sat":
                vm = {}
                for mm in re.finditer(r"\(([A-Za-z0-9_]+)\s+(#b[01]+|#x[0-9a-fA-F]+|true|false)\)", out):
                    kv, lit = mm.group(1), mm.group(2)
                    if lit in ("true", "false"):
                        vm[kv] = 1 if lit == "true" else 0
                    else:
                        vm[kv] = int(lit[2:], 2) if lit.startswith("#b") else int(lit[2:], 16)
                in_ports = ", ".join(f"input x{i}" for i in range(k_in))
                out_ports = ", ".join(f"output y{j}" for j in range(r_out))
                vlog = [f"module win({in_ports}, {out_ports});"]
                for s in range(m_prods):
                    la_t = [f"{W}'d{vm[f'A_{s}_{k_in}']}"] + [f"({W}'d{vm[f'A_{s}_{i}']} * {{ {W-1}'d0, x{i} }})" for i in range(k_in) if vm[f"A_{s}_{i}"]]
                    lb_t = [f"{W}'d{vm[f'B_{s}_{k_in}']}"] + [f"({W}'d{vm[f'B_{s}_{i}']} * {{ {W-1}'d0, x{i} }})" for i in range(k_in) if vm[f"B_{s}_{i}"]]
                    vlog.append(f"  wire [{W-1}:0] p_{s} = ({' + '.join(la_t)}) * ({' + '.join(lb_t)});")
                at = [f"{W}'d{vm['C0']}"] + [f"({W}'d{vm[f'D_{i}']} * {{ {W-1}'d0, x{i} }})" for i in range(k_in) if vm[f"D_{i}"]]
                at += [f"({W}'d{vm[f'G_{s}']} * p_{s})" for s in range(m_prods) if vm[f"G_{s}"]]
                vlog.append(f"  wire [{W-1}:0] acc = {' + '.join(at)};")
                for j in range(r_out):
                    b_sel = next(b for b in range(W) if vm.get(f"SEL_{j}_{b}", 0) == 1)
                    inv = "~" if vm[f"INV_{j}"] else ""
                    vlog.append(f"  assign y{j} = {inv}acc[{b_sel}];")
                vlog.append("endmodule")
                sub = verilog_to_subaig("\n".join(vlog))
                if len(sub.gates) <= best_cnt:
                    best_cnt = len(sub.gates)
                    best_sub = sub
                    best_tag = f"Z{1<<W}_acc_m{m_prods}"

    # Template 2: Depth-1 Parallel Z/8Z & Z/4Z Carry Core
    for W, m_prods, sparse in [(3, 1, True), (3, 1, False), (2, 2, False), (3, 2, True)]:
        if best_cnt <= 2:
            break
        mod = 1 << W
        lines = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
        vnames = []
        for s in range(m_prods):
            for side in ["A", "B"]:
                for i in range(k_in + 1):
                    vn = f"{side}_{s}_{i}"; vnames.append(vn)
                    lines.append(f"(declare-const {vn} (_ BitVec {W}))")
                    if sparse and i < k_in:
                        lines.append(f"(assert (or (= {vn} (_ bv0 {W})) (= {vn} (_ bv1 {W})) (= {vn} (_ bv{mod-1} {W}))))")
        for j in range(r_out):
            vn0 = f"C0_{j}"; vnames.append(vn0)
            lines.append(f"(declare-const {vn0} (_ BitVec {W}))")
            for i in range(k_in):
                vnl = f"D_{j}_{i}"; vnames.append(vnl)
                lines.append(f"(declare-const {vnl} (_ BitVec {W}))")
            for s in range(m_prods):
                vng = f"G_{j}_{s}"; vnames.append(vng)
                lines.append(f"(declare-const {vng} (_ BitVec {W}))")

        for r in range(n_rows):
            for s in range(m_prods):
                la = [f"A_{s}_{k_in}"] + [f"A_{s}_{i}" for i in range(k_in) if (r >> i) & 1]
                lb = [f"B_{s}_{k_in}"] + [f"B_{s}_{i}" for i in range(k_in) if (r >> i) & 1]
                ea = la[0]
                for t in la[1:]: ea = f"(bvadd {ea} {t})"
                eb = lb[0]
                for t in lb[1:]: eb = f"(bvadd {eb} {t})"
                lines.append(f"(define-fun P_{r}_{s} () (_ BitVec {W}) (bvmul {ea} {eb}))")
            for j in range(r_out):
                yb = (target_tts[j] >> r) & 1
                ts = [f"C0_{j}"] + [f"D_{j}_{i}" for i in range(k_in) if (r >> i) & 1] + [f"(bvmul G_{j}_{s} P_{r}_{s})" for s in range(m_prods)]
                layer = ts
                while len(layer) > 1:
                    layer = [f"(bvadd {layer[u]} {layer[u+1]})" if u+1 < len(layer) else layer[u] for u in range(0, len(layer), 2)]
                lines.append(f"(assert (= ((_ extract {W-1} {W-1}) {layer[0]}) #b{yb}))")

        lines += ["(check-sat)", "(get-value (" + " ".join(vnames) + "))"]
        st, out = run_smt_fast("\n".join(lines) + "\n", timeout_s=1.0)
        if st != "sat":
            continue
        vm = {mm.group(1): (int(mm.group(2)[2:], 2) if mm.group(2).startswith("#b") else int(mm.group(2)[2:], 16))
              for mm in re.finditer(r"\(([A-Za-z0-9_]+)\s+(#b[01]+|#x[0-9a-fA-F]+)\)", out)}
        ok = True
        for r in range(n_rows):
            xb = [(r >> i) & 1 for i in range(k_in)]
            ps = [((vm[f"A_{s}_{k_in}"] + sum(vm[f"A_{s}_{i}"] * xb[i] for i in range(k_in))) *
                   (vm[f"B_{s}_{k_in}"] + sum(vm[f"B_{s}_{i}"] * xb[i] for i in range(k_in)))) % mod
                  for s in range(m_prods)]
            for j in range(r_out):
                acc = (vm[f"C0_{j}"] + sum(vm[f"D_{j}_{i}"] * xb[i] for i in range(k_in)) + sum(vm[f"G_{j}_{s}"] * ps[s] for s in range(m_prods))) % mod
                if ((acc >> (W - 1)) & 1) != ((target_tts[j] >> r) & 1):
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue

        in_ports = ", ".join(f"input x{i}" for i in range(k_in))
        out_ports = ", ".join(f"output y{j}" for j in range(r_out))
        vlog = [f"module win({in_ports}, {out_ports});"]
        for s in range(m_prods):
            la_t = [f"{W}'d{vm[f'A_{s}_{k_in}']}"] + [f"({W}'d{vm[f'A_{s}_{i}']} * {{ {W-1}'d0, x{i} }})" for i in range(k_in) if vm[f"A_{s}_{i}"]]
            lb_t = [f"{W}'d{vm[f'B_{s}_{k_in}']}"] + [f"({W}'d{vm[f'B_{s}_{i}']} * {{ {W-1}'d0, x{i} }})" for i in range(k_in) if vm[f"B_{s}_{i}"]]
            vlog.append(f"  wire [{W-1}:0] p_{s} = ({' + '.join(la_t)}) * ({' + '.join(lb_t)});")
        for j in range(r_out):
            at = [f"{W}'d{vm[f'C0_{j}']}"] + [f"({W}'d{vm[f'D_{j}_{i}']} * {{ {W-1}'d0, x{i} }})" for i in range(k_in) if vm[f"D_{j}_{i}"]]
            at += [f"({W}'d{vm[f'G_{j}_{s}']} * p_{s})" for s in range(m_prods) if vm[f"G_{j}_{s}"]]
            vlog.append(f"  wire [{W-1}:0] acc_{j} = {' + '.join(at)};")
            vlog.append(f"  assign y{j} = acc_{j}[{W-1}];")
        vlog.append("endmodule")
        sub = verilog_to_subaig("\n".join(vlog))
        if len(sub.gates) <= best_cnt:
            best_cnt = len(sub.gates)
            best_sub = sub
            best_tag = f"Z{1<<W}_m{m_prods}"

    return best_sub, best_tag


def splice_window(main_aig, leaves, roots, sub_aig):
    new_gates = dict(main_aig.gates)
    max_v = max([main_aig.n_pis] + list(new_gates.keys()))
    sub_order = sub_aig.topo_order()
    var_map = {0: 0}

    # Parse sub_aig symbol table if present (`i0 x2`, `o0 y1`) so port order is 100% exact!
    pi_idx_to_leaf = {idx: leaves[idx] for idx in range(len(leaves))}
    po_slot_for_root = {j: j for j in range(len(roots))}
    if sub_aig.sym_tail:
        for ln in sub_aig.sym_tail.decode("ascii", errors="ignore").splitlines():
            s = ln.strip()
            if s == "c":
                break
            m_in = re.match(r"^i(\d+)\s+x(\d+)$", s)
            if m_in:
                pi_slot, x_idx = int(m_in.group(1)), int(m_in.group(2))
                if 0 <= x_idx < len(leaves):
                    pi_idx_to_leaf[pi_slot] = leaves[x_idx]
            m_out = re.match(r"^o(\d+)\s+y(\d+)$", s)
            if m_out:
                po_slot, y_idx = int(m_out.group(1)), int(m_out.group(2))
                if 0 <= y_idx < len(roots):
                    po_slot_for_root[y_idx] = po_slot

    for pi_slot, lf_var in pi_idx_to_leaf.items():
        var_map[pi_slot + 1] = 2 * lf_var

    for sv in sub_order:
        sl0, sl1 = sub_aig.gates[sv]
        ml0 = var_map[sl0 >> 1] ^ (sl0 & 1)
        ml1 = var_map[sl1 >> 1] ^ (sl1 & 1)
        max_v += 1
        new_gates[max_v] = (ml0, ml1)
        var_map[sv] = 2 * max_v

    repl_lit = {}
    for j, rv in enumerate(roots):
        spl = sub_aig.po_lits[po_slot_for_root[j]]
        repl_lit[rv] = var_map[spl >> 1] ^ (spl & 1)

    def remap_lit(lit):
        v, c = lit >> 1, lit & 1
        if v in repl_lit:
            return repl_lit[v] ^ c
        return lit

    final_gates = {}
    for gv, (l0, l1) in new_gates.items():
        if gv in repl_lit:
            continue
        final_gates[gv] = (remap_lit(l0), remap_lit(l1))
    final_pos = [remap_lit(pl) for pl in main_aig.po_lits]
    return AIG(main_aig.n_pis, final_pos, final_gates, main_aig.sym_tail)


# ============================================================================
# 5. Benchmark Driver Across EPFL Suite
# ============================================================================
def optimize_epfl_benchmark(sub_dir, name, max_queries=35):
    orig_aig = os.path.join(EPFL_DIR, sub_dir, f"{name}.aig")
    work_dir = tempfile.mkdtemp(prefix=f"atg_epfl_{name}_")
    abc_base_path = os.path.join(work_dir, f"{name}_abc_conv.aig")
    atg_best_path = os.path.join(work_dir, f"{name}_atg_opt.aig")

    t0 = time.time()
    raw_g, raw_l = get_aig_metrics(orig_aig)
    base_g, base_l = abc_converge_baseline(orig_aig, abc_base_path)
    base_lut_a, base_lut_al = get_lut6_metrics(abc_base_path)

    shutil.copyfile(abc_base_path, atg_best_path)
    cur_aig = AIG.read_binary_aig(atg_best_path)
    rt_path = os.path.join(work_dir, "rt.aig")
    cur_aig.write_binary_aig(rt_path)
    assert verify_cec(orig_aig, rt_path), f"Round-trip AIGER CEC failed on {name}!"

    cur_g, cur_l = base_g, base_l
    best_lut_a, best_lut_al = base_lut_a, base_lut_al
    best_lut_path = os.path.join(work_dir, f"{name}_best_lut.aig")
    shutil.copyfile(abc_base_path, best_lut_path)

    wins_accepted = 0
    tag_hist = collections.Counter()
    tt_cache = {}  # (k_in, tuple(tts)) -> (sub_aig, tag)
    tried_window_keys = set()
    smt_queries = 0

    while smt_queries < max_queries:
        windows = extract_multi_output_windows(cur_aig, k_max=5, min_owned=5)
        progressed = False
        for owned_cnt, leaves, roots, cone_topo in windows:
            if smt_queries >= max_queries:
                break
            tts = simulate_window_tt(cur_aig, leaves, roots, cone_topo)
            tt_key = (len(leaves), tuple(tts))
            win_instance_key = (tuple(leaves), tuple(roots), tt_key)
            if win_instance_key in tried_window_keys:
                continue
            tried_window_keys.add(win_instance_key)

            if tt_key in tt_cache:
                sub, wtag = tt_cache[tt_key]
            else:
                smt_queries += 1
                sub, wtag = synth_window_2adic(len(leaves), len(roots), tts, owned_cnt + 1)
                tt_cache[tt_key] = (sub, wtag)

            if sub is None:
                continue
            try:
                cand_aig = splice_window(cur_aig, leaves, roots, sub)
                cand_raw_path = os.path.join(work_dir, "cand_raw.aig")
                cand_opt_path = os.path.join(work_dir, "cand_opt.aig")
                cand_aig.write_binary_aig(cand_raw_path)
            except ValueError:
                continue

            run_abc(f"read {cand_raw_path}; strash; dc2; {COMPRESS2RS}; write_aiger -s {cand_opt_path}")
            cg1, cl1 = get_aig_metrics(cand_raw_path)
            cg2, cl2 = get_aig_metrics(cand_opt_path) if os.path.exists(cand_opt_path) else (999999999, 999999)

            pick_path = cand_opt_path if (0 <= cg2 <= cg1) else cand_raw_path
            cg, cl = (cg2, cl2) if pick_path == cand_opt_path else (cg1, cl1)

            if cur_g <= 4000 and 0 <= cg <= cur_g + 4:
                la, lal = get_lut6_metrics(pick_path)
                if 0 < la < best_lut_a or (la == best_lut_a and 0 < lal < best_lut_al):
                    if verify_cec(orig_aig, pick_path):
                        best_lut_a, best_lut_al = la, lal
                        shutil.copyfile(pick_path, best_lut_path)

            if 0 <= cg < cur_g or (cg == cur_g and 0 < cl < cur_l):
                if verify_cec(orig_aig, pick_path):
                    shutil.copyfile(pick_path, atg_best_path)
                    cur_aig = AIG.read_binary_aig(atg_best_path)
                    cur_g, cur_l = cg, cl
                    wins_accepted += 1
                    tag_hist[wtag] += 1
                    progressed = True
                    break
        if not progressed:
            break

    la_from_aig, lal_from_aig = get_lut6_metrics(atg_best_path)
    if 0 < la_from_aig < best_lut_a or (la_from_aig == best_lut_a and lal_from_aig < best_lut_al):
        best_lut_a, best_lut_al = la_from_aig, lal_from_aig

    cec_ok = verify_cec(orig_aig, atg_best_path) and verify_cec(orig_aig, best_lut_path)
    el = time.time() - t0

    out_save_dir = os.environ.get("EPFL_OUT_DIR", "./epfl_results")
    os.makedirs(out_save_dir, exist_ok=True)
    shutil.copyfile(atg_best_path, os.path.join(out_save_dir, f"{name}_atg.aig"))
    shutil.rmtree(work_dir, ignore_errors=True)

    d_and = cur_g - base_g
    d_lev = cur_l - base_l
    d_lut = best_lut_a - base_lut_a
    th_str = ",".join(f"{k}:{v}" for k, v in sorted(tag_hist.items())) if tag_hist else "-"
    return (
        f"  {name:10s} | Raw {raw_g:5d}/{raw_l:3d}L | ABC-Conv {base_g:5d}/{base_l:3d}L -> ATG+ABC {cur_g:5d}/{cur_l:3d}L ({d_and:+4d} AND, {d_lev:+3d}L)"
        f" | LUT6: {base_lut_a:4d}/{base_lut_al:3d}L -> {best_lut_a:4d}/{best_lut_al:3d}L ({d_lut:+3d} LUT)"
        f" | wins={wins_accepted} [{th_str}] | CEC={'PASS' if cec_ok else 'FAIL'} ({el:.1f}s)"
    )


def _run_one(args):
    return optimize_epfl_benchmark(*args)


if __name__ == "__main__":
    print("=" * 136)
    print("ATG 2-ADIC MULTI-OUTPUT WINDOW REWRITER vs. CONVERGED BERKELEY ABC (RESYN2+RESYN2RS+COMPRESS2RS+DC2) ON EPFL BENCHMARKS")
    print("=" * 136, flush=True)
    suite = [
        ("random_control", "int2float", 28),
        ("random_control", "ctrl",      28),
        ("random_control", "router",    28),
        ("random_control", "cavlc",     32),
        ("random_control", "dec",       25),
        ("random_control", "priority",  28),
        ("random_control", "i2c",       32),
        ("arithmetic",     "adder",     25),
        ("arithmetic",     "bar",       25),
        ("arithmetic",     "max",       28),
        ("arithmetic",     "sin",       35),
    ]
    with concurrent.futures.ProcessPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(_run_one, item) for item in suite]
        for f in futs:
            print(f.result(), flush=True)

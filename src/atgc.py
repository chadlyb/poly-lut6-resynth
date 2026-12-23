#!/usr/bin/env python3
"""
atgc.py v1.3 — Adelic Tensor Geometry HDL Compiler & Multi-Tier Verifier
Upgrades in v1.3:
  1. Tier-0 Farkas-Syzygy Two-Error Cut-Capacity Pass (`D_cut*(r, S/L)`): kills infeasible Two-Error
     (`l_inf > 0`) networks statically in 0.000s via exact LP syzygy bounds over {-1,0,+1}^r and R^r.
  2. Greedy Einsum Intermediate Tensor Contraction + 2-Bit Ternary MUX Lowering in QF_BV SMT-LIB2,
     plus `enum_wrap_z` & native 2^q modular bit-width lowering + multi-summand symmetry breaking.
  3. Live Tier-0 Smith Normal Form (Phi_p) & Modular Cut-Rank Static Analyzer across all external cuts.
  4. Dynamic-Bitset C-Ring Backend (zero silent neighbor truncation) + Native Site-Symmetric k-Cycle.
"""
import itertools
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

Point2D = Tuple[float, float]


# ============================================================================
# 1. 2D PLANAR GEOMETRY & p-ADIC SMITH NORMAL FORM
# ============================================================================
def dist2d(p: Point2D, q: Point2D) -> float:
    return math.hypot(p[0] - q[0], p[1] - q[1])


def convex_hull_2d(pts: Sequence[Point2D]) -> List[Point2D]:
    unique = sorted(set((round(x, 12), round(y, 12)) for x, y in pts))
    if len(unique) <= 1:
        return list(unique)

    def cross(o: Point2D, a: Point2D, b: Point2D) -> float:
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    lower: List[Point2D] = []
    for p in unique:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 1e-12:
            lower.pop()
        lower.append(p)
    upper: List[Point2D] = []
    for p in reversed(unique):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 1e-12:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def half_perimeter(pts: Sequence[Point2D]) -> float:
    hull = convex_hull_2d(pts)
    if len(hull) <= 1:
        return 0.0
    if len(hull) == 2:
        return dist2d(hull[0], hull[1])
    return 0.5 * sum(dist2d(hull[i], hull[(i + 1) % len(hull)]) for i in range(len(hull)))


def p_valuation(n: int, p: int, q_cap: int) -> int:
    n = abs(n) % (p ** q_cap)
    if n == 0:
        return q_cap
    v = 0
    while v < q_cap and (n % p == 0):
        n //= p
        v += 1
    return v


def mod_inv_coprime(a: int, mod: int) -> int:
    a %= mod
    t, new_t, r, new_r = 0, 1, mod, a
    while new_r != 0:
        quot = r // new_r
        t, new_t = new_t, t - quot * new_t
        r, new_r = new_r, r - quot * new_r
    if r != 1:
        raise ValueError(f"{a} not invertible mod {mod}")
    return t % mod


def smith_p_adic_profile(mat: List[List[int]], p: int, q: int) -> Tuple[List[int], float]:
    """
    Computes exact p-adic valuation exponents (a_1 <= a_2 <= ...) of a matrix over Z / p^q Z
    via pivot-valuation Gaussian/Smith elimination, returning (exponents, Phi_p = sum_{a_i < q} p^{-a_i}).
    """
    mod = p ** q
    rows, cols = len(mat), (len(mat[0]) if mat else 0)
    M = [[mat[r][c] % mod for c in range(cols)] for r in range(rows)]
    exponents: List[int] = []
    for k in range(min(rows, cols)):
        best_v, pr, pc = q + 1, -1, -1
        for r in range(k, rows):
            for c in range(k, cols):
                v = p_valuation(M[r][c], p, q)
                if v < best_v:
                    best_v, pr, pc = v, r, c
                    if best_v == 0:
                        break
            if best_v == 0:
                break
        if best_v >= q:
            exponents.append(q)
            continue
        M[k], M[pr] = M[pr], M[k]
        for r in range(rows):
            M[r][k], M[r][pc] = M[r][pc], M[r][k]
        p_pow = p ** best_v
        inv_u = mod_inv_coprime((M[k][k] // p_pow) % mod, mod)
        for c in range(k, cols):
            M[k][c] = (M[k][c] * inv_u) % mod
        for r in range(k + 1, rows):
            if M[r][k] != 0:
                factor = (M[r][k] // p_pow) % mod
                for c in range(k, cols):
                    M[r][c] = (M[r][c] - factor * M[k][c]) % mod
        for c in range(k + 1, cols):
            M[k][c] = 0
        exponents.append(best_v)
    return exponents, sum((p ** (-a)) for a in exponents if a < q)


# ============================================================================
# 2. ATGL IR & COMPILER CORE
# ============================================================================
@dataclass
class Terminal:
    name: str
    channels: int
    pos: Point2D
    is_relay: bool = False


@dataclass
class Link:
    name: str
    endpoints: Tuple[str, ...]
    states: int


@dataclass
class ATGNetwork:
    name: str
    prime: int = 2
    exponent: int = 3
    summands: int = 1
    coeff_domain: str = "ternary"
    signal_amp: int = 1
    archimedean_l_inf: int = 0
    site_symmetric: bool = False          # Share identical local map L across isomorphic ring terminals
    break_channel_sym: bool = False       # Order channels lexicographically on Terminal 0
    backend: str = "auto"                 # "auto", "smt", or "c_ring"
    timeout_sec: int = 25
    terminals: Dict[str, Terminal] = field(default_factory=dict)
    links: List[Link] = field(default_factory=list)
    custom_target: Optional[Dict[Tuple[int, ...], int]] = None

    def add_terminal(self, name: str, channels: int, x: float, y: float, is_relay: bool = False) -> None:
        self.terminals[name] = Terminal(name, channels, (x, y), is_relay=is_relay)

    def add_relay(self, name: str, x: float, y: float) -> None:
        self.terminals[name] = Terminal(name, 1, (x, y), is_relay=True)

    @property
    def external_terminals(self) -> List[Terminal]:
        return [t for t in self.terminals.values() if not t.is_relay]

    @property
    def relay_terminals(self) -> List[Terminal]:
        return [t for t in self.terminals.values() if t.is_relay]

    def add_link(self, name: str, endpoints: Sequence[str], states: int) -> None:
        for ep in endpoints:
            if ep not in self.terminals:
                raise KeyError(f"Unknown terminal '{ep}'")
        self.links.append(Link(name, tuple(endpoints), states))

    @property
    def modulus(self) -> int:
        return self.prime ** self.exponent

    def ext_target_val(self, ext_idx: Tuple[int, ...]) -> int:
        if self.custom_target is not None:
            return self.custom_target.get(ext_idx, 0)
        return self.signal_amp if len(set(ext_idx)) == 1 else 0

    def target_val(self, idx_tuple: Tuple[int, ...]) -> int:
        t_list = list(self.terminals.values())
        ext_idx = tuple(idx_tuple[i] for i, t in enumerate(t_list) if not t.is_relay)
        return self.ext_target_val(ext_idx)

    def _compute_cut_snf_ranks(self) -> Dict[frozenset, Tuple[int, float, List[int]]]:
        """
        For L_inf == 0 (exact congruence mod p^q), computes exact Z/p^qZ Smith Normal Form
        module rank R_SNF and Phi_p across every external terminal bipartition S_ext | ~S_ext.
        """
        ext_list = self.external_terminals
        k_ext = len(ext_list)
        if self.archimedean_l_inf > 0 or k_ext < 2:
            return {}
        total_entries = 1
        for t in ext_list:
            total_entries *= t.channels
        if total_entries > 4096 or k_ext > 10:
            return {}

        # Fast analytical path for diagonal Copy tensor!
        if self.custom_target is None:
            s_val = p_valuation(self.signal_amp, self.prime, self.exponent)
            min_d = min(t.channels for t in ext_list)
            exps = [s_val] * min_d
            rnk = min_d if s_val < self.exponent else 0
            phi_p = (min_d * (self.prime ** (-s_val))) if s_val < self.exponent else 0.0
            res: Dict[frozenset, Tuple[int, float, List[int]]] = {}
            anchor = ext_list[0].name
            others = [t.name for t in ext_list[1:]]
            for mask in range(1, 1 << len(others)):
                s_ext = frozenset(others[i] for i in range(len(others)) if (mask >> i) & 1)
                if len(s_ext) < k_ext:
                    res[s_ext] = (rnk, phi_p, exps)
            return res

        # General custom target matricization SNF over Z / p^q Z
        ext_names = [t.name for t in ext_list]
        ext_dims = [t.channels for t in ext_list]
        res = {}
        other_idxs = list(range(1, k_ext))
        for mask in range(1, 1 << len(other_idxs)):
            side_a = [other_idxs[i] for i in range(len(other_idxs)) if (mask >> i) & 1]
            if not side_a:
                continue
            side_b = [i for i in range(k_ext) if i not in side_a]
            rows_iter = list(itertools.product(*(range(ext_dims[i]) for i in side_a)))
            cols_iter = list(itertools.product(*(range(ext_dims[i]) for i in side_b)))
            if len(rows_iter) * len(cols_iter) > 4096:
                continue
            mat: List[List[int]] = []
            idx_buf = [0] * k_ext
            for r_tup in rows_iter:
                for pos, val in zip(side_a, r_tup):
                    idx_buf[pos] = val
                row_vals: List[int] = []
                for c_tup in cols_iter:
                    for pos, val in zip(side_b, c_tup):
                        idx_buf[pos] = val
                    row_vals.append(self.ext_target_val(tuple(idx_buf)) % self.modulus)
                mat.append(row_vals)
            exps, phi_p = smith_p_adic_profile(mat, self.prime, self.exponent)
            rnk = sum(1 for a in exps if a < self.exponent)
            s_ext_names = frozenset(ext_names[i] for i in side_a)
            res[s_ext_names] = (rnk, phi_p, exps)
        return res

    def analyze_ledger(self) -> Dict[str, object]:
        ext_list = self.external_terminals
        if not ext_list:
            raise ValueError("Network must have at least one external terminal")
        hull_delta = half_perimeter([t.pos for t in ext_list])
        single_supply = 0.0
        link_breakdown = []
        total_wire_states = 1
        for lk in self.links:
            d_lk = half_perimeter([self.terminals[ep].pos for ep in lk.endpoints])
            cost = d_lk * math.log2(lk.states)
            single_supply += cost
            total_wire_states *= lk.states
            link_breakdown.append((lk.name, lk.endpoints, lk.states, d_lk, cost))

        super_tax = hull_delta * math.log2(self.summands) if self.summands > 1 else 0.0
        total_supply = single_supply + super_tax
        min_chan = min(t.channels for t in ext_list)
        demand = hull_delta * math.log2(min_chan) if self.custom_target is None else float("nan")

        if self.coeff_domain == "ternary":
            max_z = self.summands * total_wire_states
            max_target = max(abs(self.signal_amp), max((abs(v) for v in (self.custom_target or {}).values()), default=0))
            squeeze_threshold = max(max_z + self.archimedean_l_inf, max_z + max_target)
            squeeze_locked = self.modulus > squeeze_threshold
        else:
            max_z, squeeze_threshold, squeeze_locked = None, None, False

        snf_by_ext_cut = self._compute_cut_snf_ranks()

        t_keys = list(self.terminals.keys())
        ext_keys = {t.name for t in ext_list}
        k_t = len(t_keys)
        min_cut_bits = float("inf")
        min_cut_states = None
        bottleneck_cut = None
        bottleneck_snf = None
        bottleneck_farkas_dmax = None
        cut_deficit = False
        worst_slack_states = float("inf")
        req_cut_bits = 0.0

        sig_abs = abs(self.signal_amp)
        ell = self.archimedean_l_inf
        apply_farkas = (
            self.custom_target is None
            and ell > 0
            and sig_abs > ell
            and bool(squeeze_locked)
        )

        def farkas_dmax_for_cut(r_states: int, single_term_cut: bool) -> Optional[int]:
            if not apply_farkas:
                return None
            # Universal R^r collapse law: ||c||_1 / ||c||_inf <= r + 1 => overcompleteness impossible when |S|/L > r!
            d_cap: Optional[int] = r_states if (sig_abs > r_states * ell) else None
            if single_term_cut and self.coeff_domain == "ternary" and self.summands == 1:
                t_cap: Optional[int] = None
                if r_states == 1:
                    t_cap = 1
                elif r_states == 2:
                    t_cap = 3 if (sig_abs <= 2 * ell) else 2
                elif r_states == 3:
                    if 2 * sig_abs <= 3 * ell:
                        t_cap = 7
                    elif sig_abs <= 2 * ell:
                        t_cap = 6
                    elif sig_abs <= 3 * ell:
                        t_cap = 4
                    else:
                        t_cap = 3
                elif r_states == 4:
                    if sig_abs > 4 * ell:
                        t_cap = 4
                    elif sig_abs > 3 * ell:
                        t_cap = 5
                    elif 2 * sig_abs >= 5 * ell:
                        t_cap = 6
                    elif 3 * sig_abs >= 7 * ell:
                        t_cap = 7
                    elif 3 * sig_abs >= 5 * ell:
                        t_cap = 12
                    elif 2 * sig_abs >= 3 * ell:
                        t_cap = 16
                    elif 5 * sig_abs >= 6 * ell:
                        t_cap = 21
                if t_cap is not None:
                    d_cap = t_cap if d_cap is None else min(d_cap, t_cap)
            return d_cap

        if k_t <= 16 and len(ext_list) >= 2:
            anchor = ext_list[0].name
            other_keys = [k for k in t_keys if k != anchor]
            for mask in range(1, 1 << len(other_keys)):
                S_set = {other_keys[i] for i in range(len(other_keys)) if (mask >> i) & 1}
                S_ext = frozenset(S_set & ext_keys)
                if not S_ext or len(S_ext) == len(ext_keys):
                    continue
                cross_states = self.summands
                for lk in self.links:
                    ep_set = set(lk.endpoints)
                    if (ep_set & S_set) and (ep_set - S_set):
                        cross_states *= lk.states
                cross_bits = math.log2(cross_states)

                single_term = (len(S_set) == 1) or (k_t - len(S_set) == 1)
                f_dmax = farkas_dmax_for_cut(cross_states, single_term)

                snf_entry = snf_by_ext_cut.get(S_ext)
                if self.archimedean_l_inf == 0:
                    req_states = snf_entry[0] if snf_entry is not None else 0
                    slack = cross_states - req_states
                    is_def = cross_states < req_states
                elif f_dmax is not None:
                    req_states = min_chan
                    slack = f_dmax - min_chan
                    is_def = min_chan > f_dmax
                else:
                    req_states = 0
                    slack = cross_states
                    is_def = False

                if (slack < worst_slack_states) or (slack == worst_slack_states and cross_bits < min_cut_bits):
                    worst_slack_states = slack
                    min_cut_bits = cross_bits
                    min_cut_states = cross_states
                    bottleneck_cut = (sorted(S_set), sorted(set(t_keys) - S_set))
                    bottleneck_snf = snf_entry
                    bottleneck_farkas_dmax = f_dmax
                    req_cut_bits = math.log2(req_states) if req_states > 0 else 0.0
                    if is_def:
                        cut_deficit = True

        return {
            "min_cut_bits": min_cut_bits,
            "min_cut_states": min_cut_states,
            "bottleneck_cut": bottleneck_cut,
            "bottleneck_snf": bottleneck_snf,
            "bottleneck_farkas_dmax": bottleneck_farkas_dmax,
            "req_cut_bits": req_cut_bits,
            "cut_deficit": cut_deficit,
            "hull_delta": hull_delta,
            "single_supply": single_supply,
            "super_tax": super_tax,
            "total_supply": total_supply,
            "demand": demand,
            "excess_ratio": (demand / total_supply) if (not math.isnan(demand) and total_supply > 0) else float("nan"),
            "link_breakdown": link_breakdown,
            "max_unwrapped_z": max_z,
            "squeeze_threshold": squeeze_threshold,
            "squeeze_locked": squeeze_locked,
        }

    def print_ledger(self) -> Dict[str, object]:
        info = self.analyze_ledger()
        print("=" * 78)
        print(f"ATGC v1.3 STATIC LEDGER :: Network '{self.name}'")
        print("=" * 78)
        ext_desc = ", ".join(f"{t.name}(D={t.channels})@({t.pos[0]:.3f},{t.pos[1]:.3f})" for t in self.external_terminals)
        print(f"  External Terminals : {ext_desc}")
        if self.relay_terminals:
            rel_desc = ", ".join(f"{r.name}@({r.pos[0]:.3f},{r.pos[1]:.3f})" for r in self.relay_terminals)
            print(f"  Steiner Relays     : {rel_desc} (internal D=1 synthesized router tensors)")
        print(f"  Global Hull Delta  : {info['hull_delta']:.4f}")
        for nm, eps, st, dlk, cst in info["link_breakdown"]:
            kind = "Wire" if len(eps) == 2 else f"{len(eps)}-Hub"
            print(f"  {kind:6s} '{nm:6s}'    : {eps} | {st} states * Delta={dlk:.4f} -> {cst:.4f}")
        if self.summands > 1:
            print(f"  Superposition (m={self.summands}): +{info['super_tax']:.4f}")
        if not math.isnan(info["demand"]):
            verdict = "SUPPLY >= DEMAND" if info["total_supply"] + 1e-9 >= info["demand"] else "PLANAR DEFICIT!"
            print(f"  ATG Planar Budget  : Supply={info['total_supply']:.4f} vs Demand={info['demand']:.4f} (Ratio={info['excess_ratio']:.3f}) [{verdict}]")
        print(f"  Adelic Ring & Norm : Z/{self.prime}^{self.exponent}Z (mod {self.modulus}) | {self.coeff_domain} | Signal={self.signal_amp}, |L|<={self.archimedean_l_inf}")
        if info["max_unwrapped_z"] is not None:
            if info["squeeze_locked"]:
                print(f"  Two-Error Squeeze  : LOCKED (mod {self.modulus} > {info['squeeze_threshold']} -> Compiler elides `bvurem` dividers, 2-bit MUX + Einsum Z mode!)")
            else:
                print(f"  Two-Error Squeeze  : WRAP_EXPLOIT_OPEN (|Z|<={info['max_unwrapped_z']} can wrap mod {self.modulus} -> Factorized modular SMT2!)")
        if info["bottleneck_cut"] is not None:
            s_a, s_b = info["bottleneck_cut"]
            c_stat = "CUT DEFICIT -> STATICALLY UNSAT!" if info["cut_deficit"] else "OK"
            snf_note = ""
            if info["bottleneck_snf"] is not None:
                rnk, phi_p, exps = info["bottleneck_snf"]
                exp_preview = exps if len(exps) <= 8 else (exps[:8] + ["..."])
                snf_note = f" | SNF rank={rnk}, Phi_{self.prime}={phi_p:.3f}, v_p={exp_preview}"
            elif info.get("bottleneck_farkas_dmax") is not None:
                snf_note = f" | Farkas-Syzygy Two-Error D_cut*={info['bottleneck_farkas_dmax']}"
            print(f"  Min-Cut Bottleneck : {s_a} | {s_b} -> {info['min_cut_bits']:.2f} bits ({info['min_cut_states']} states){snf_note} [{c_stat}]")
        return info

    def is_simple_2state_ring(self) -> bool:
        """Detects a closed k-cycle (k >= 3) of 2-state pairwise wires (m=1, uniform D, no relays, ternary)."""
        if self.relay_terminals:
            return False
        t_names = list(self.terminals.keys())
        k = len(t_names)
        if k < 3 or len(self.links) != k or self.summands != 1:
            return False
        if self.custom_target is not None or self.coeff_domain != "ternary":
            return False
        if not self.site_symmetric and k not in (3, 4):
            return False
        chans = {self.terminals[t].channels for t in t_names}
        if len(chans) != 1:
            return False
        for i in range(k):
            lk = self.links[i]
            if lk.states != 2 or len(lk.endpoints) != 2:
                return False
            if lk.endpoints != (t_names[i], t_names[(i + 1) % k]):
                return False
        return True

    def solve_c_ring(self, workers: int = 10) -> Dict[str, object]:
        t_names = list(self.terminals.keys())
        k_legs = len(t_names)
        D_target = self.terminals[t_names[0]].channels

        # Tier-0 Exact Subrank Edge-Contraction Theorem (Strassen <2,2,2> reduction over Z / fields):
        if self.archimedean_l_inf == 0 and self.signal_amp != 0 and D_target >= 3:
            print(f"  -> STATIC COMPILER VERDICT (0.000s): UNSAT — Killed by {k_legs}-Cycle Edge-Contraction to <2,2,2> Exact Subrank 2!")
            return {"status": "STATIC_UNSAT", "elapsed": 0.0, "d_max": 2}

        engine_bin = os.environ.get("ATGC_RING_ENGINE") or shutil.which("atgc_ring_engine") or os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin", "atgc_ring_engine")
        sym_flag = "1" if self.site_symmetric else "0"
        t0 = time.time()
        proc = subprocess.run(
            [engine_bin, str(k_legs), str(D_target), str(self.signal_amp), str(self.archimedean_l_inf), str(workers), sym_flag],
            capture_output=True,
            text=True,
        )
        elapsed = time.time() - t0
        lines = [ln.strip() for ln in proc.stdout.strip().splitlines() if ln.strip()]
        if not lines or not lines[0].startswith("RESULT"):
            raise RuntimeError(f"C ring engine failed: {proc.stderr}")

        parts = lines[0].split()
        verdict, best_d, n_cand, n_orbits = parts[1], int(parts[2]), int(parts[3]), int(parts[4])
        max_m_str = f", max_deg={parts[5]}" if len(parts) >= 6 else ""
        mode_tag = "SYM-C-RING" if self.site_symmetric else f"ARM64 C-RING ({workers} cores)"
        if verdict == "UNSAT":
            print(f"  -> {mode_tag} VERDICT ({elapsed:.3f}s | {n_cand} cands -> {n_orbits} orbits{max_m_str}): UNSAT — True D_max = {best_d} < {D_target}!")
            return {"status": "UNSAT", "elapsed": elapsed, "d_max": best_d}

        mats = [[None for _ in range(k_legs)] for _ in range(D_target)]
        for ln in lines[1:]:
            if ln.startswith("MAT"):
                _, cs, ts, v0, v1, v2, v3 = ln.split()
                mats[int(cs)][int(ts)] = (int(v0), int(v1), int(v2), int(v3))

        # Independent D^k audit via sequential 2x2 matrix multiplication (fast even for k=6..10!)
        diag_z = []
        off_hist: Dict[int, int] = {}
        max_abs_l = 0
        for idx_tup in itertools.product(range(D_target), repeat=k_legs):
            # Product M_0 * M_1 * ... * M_{k-1}
            p0, p1, p2, p3 = mats[idx_tup[0]][0]
            for t_i in range(1, k_legs):
                q0, q1, q2, q3 = mats[idx_tup[t_i]][t_i]
                p0, p1, p2, p3 = (
                    p0 * q0 + p1 * q2,
                    p0 * q1 + p1 * q3,
                    p2 * q0 + p3 * q2,
                    p2 * q1 + p3 * q3,
                )
            z = p0 + p3
            tgt = self.target_val(idx_tup)
            max_abs_l = max(max_abs_l, abs(tgt - z))
            if len(set(idx_tup)) == 1:
                diag_z.append(z)
            else:
                off_hist[z] = off_hist.get(z, 0) + 1

        assert all(x == self.signal_amp for x in diag_z), f"Audit mismatch on diagonal: {diag_z}"
        assert max_abs_l <= self.archimedean_l_inf, f"Audit mismatch on L: {max_abs_l}"

        h_str = ", ".join(f"{k:+d}:{off_hist[k]}" for k in sorted(off_hist))
        print(f"  -> {mode_tag} VERDICT ({elapsed:.3f}s | {n_cand} cands -> {n_orbits} orbits{max_m_str}): SAT WITNESS VERIFIED!")
        print(f"     [Independent {D_target}^{k_legs} = {D_target**k_legs}-Entry Adelic Audit: Y = Z + G + L]")
        print(f"       Unwrapped Diagonal Z : {diag_z}")
        print(f"       Off-Diagonal Z Hist  : {h_str}")
        print(f"       p-adic Wrap Error G  : ZERO (G == 0 everywhere — Exact Integer Tensor!)")
        print(f"       Archimedean Error L  : max |L| = {max_abs_l}")
        return {"status": "SAT", "elapsed": elapsed, "diag_z": diag_z, "mats": mats}

    def solve(self) -> Dict[str, object]:
        info = self.analyze_ledger()
        if info.get("cut_deficit"):
            reason = "Farkas-Syzygy Two-Error Cut Bound" if self.archimedean_l_inf > 0 else "Bipartition SNF / Cut Rank"
            print(f"  -> STATIC COMPILER VERDICT (0.000s): UNSAT — Killed by {reason} before solver!")
            return {"status": "STATIC_UNSAT", "elapsed": 0.0}
        first_d = self.terminals[list(self.terminals.keys())[0]].channels
        use_c = (self.backend == "c_ring" and bool(info.get("squeeze_locked"))) or (
            self.backend == "auto"
            and bool(info.get("squeeze_locked"))
            and self.is_simple_2state_ring()
            and (first_d >= 3 or self.site_symmetric)
        )
        if use_c:
            return self.solve_c_ring()
        return self.solve_bitwuzla()

    def solve_bitwuzla(self) -> Dict[str, object]:
        info = self.analyze_ledger()
        if info.get("cut_deficit"):
            reason = "Farkas-Syzygy Two-Error Cut Bound" if self.archimedean_l_inf > 0 else "Bipartition SNF / Cut Rank"
            print(f"  -> STATIC COMPILER VERDICT (0.000s): UNSAT — Killed by {reason} before SMT!")
            return {"status": "STATIC_UNSAT", "elapsed": 0.0}
        squeeze_locked_z = bool(info["squeeze_locked"]) and (self.coeff_domain == "ternary")
        max_z_int = int(info["max_unwrapped_z"]) if info["max_unwrapped_z"] is not None else 0
        enum_wrap_z = (not squeeze_locked_z) and (self.coeff_domain == "ternary") and (max_z_int <= 2048)
        fast_native_z = squeeze_locked_z or enum_wrap_z

        bitwuzla_bin = shutil.which("bitwuzla") or os.path.expanduser("~/oss-cad-suite/bin/bitwuzla")
        t_names = list(self.terminals.keys())
        mod = self.modulus
        k_legs = len(t_names)

        # Build ordered incident wires per terminal (incoming first, then outgoing for cyclic symmetry).
        term_incident: Dict[str, List[Tuple[int, int]]] = {tn: [] for tn in t_names}
        for tn in t_names:
            inc_first = [
                (l_idx, lk.states) for l_idx, lk in enumerate(self.links)
                if tn in lk.endpoints and lk.endpoints[-1] == tn and len(lk.endpoints) == 2
            ]
            others = [
                (l_idx, lk.states) for l_idx, lk in enumerate(self.links)
                if tn in lk.endpoints and not (lk.endpoints[-1] == tn and len(lk.endpoints) == 2)
            ]
            term_incident[tn] = inc_first + others

        term_local_states: Dict[str, int] = {}
        for tn in t_names:
            p_st = 1
            for _, st in term_incident[tn]:
                p_st *= st
            term_local_states[tn] = p_st

        total_wire_tuples = 1
        for lk in self.links:
            total_wire_tuples *= lk.states

        native_pow2_mod = (not fast_native_z) and (self.prime == 2) and (self.exponent >= 2)
        if fast_native_z:
            max_mag = max(16, max_z_int + 8)
            W = max(8, max_mag.bit_length() + 3)
        elif native_pow2_mod:
            W = self.exponent
        else:
            max_raw_sum = max(1, self.summands * total_wire_tuples * ((mod - 1) ** max(1, k_legs)))
            W = max(8, max_raw_sum.bit_length() + 2)

        def bv(val: int) -> str:
            return f"(_ bv{val % (1 << W)} {W})"

        smt_lines = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
        var_names: List[str] = []

        active_t_names = [t_names[0]] if self.site_symmetric else t_names
        neg1_val = ((1 << W) - 1) if fast_native_z else (mod - 1)
        zero_bv = bv(0)
        one_bv = bv(1)
        neg1_bv = bv(neg1_val)

        # In fast_native_z ternary mode, represent leaves as 2-bit mutually-exclusive Booleans (P_v, N_v)
        # so multiplications against leaves lower to linear-size MUXes instead of quadratic W-bit bvmul arrays!
        tern_pn_map: Dict[str, Tuple[str, str]] = {}

        for s in range(self.summands):
            for tn in active_t_names:
                D_ch = self.terminals[tn].channels
                S_loc = term_local_states[tn]
                for ch in range(D_ch):
                    for loc in range(S_loc):
                        vname = f"L_{s}_{tn}_{ch}_{loc}"
                        var_names.append(vname)
                        if fast_native_z and self.coeff_domain == "ternary":
                            pname, nname = f"P_{vname}", f"N_{vname}"
                            tern_pn_map[vname] = (pname, nname)
                            smt_lines.append(f"(declare-const {pname} Bool)")
                            smt_lines.append(f"(declare-const {nname} Bool)")
                            smt_lines.append(f"(assert (not (and {pname} {nname})))")
                            smt_lines.append(
                                f"(define-fun {vname} () (_ BitVec {W}) (ite {pname} {one_bv} (ite {nname} {neg1_bv} {zero_bv})))"
                            )
                        else:
                            smt_lines.append(f"(declare-const {vname} (_ BitVec {W}))")
                            if self.coeff_domain == "ternary":
                                smt_lines.append(
                                    f"(assert (or (= {vname} {zero_bv}) (= {vname} {one_bv}) (= {vname} {neg1_bv})))"
                                )
                            elif not native_pow2_mod:
                                smt_lines.append(f"(assert (bvult {vname} {bv(mod)}))")

        def var_ref(s: int, tn: str, ch: int, loc: int) -> str:
            owner = t_names[0] if self.site_symmetric else tn
            return f"L_{s}_{owner}_{ch}_{loc}"

        # Sign-gauge symmetry breaking across external terminals [0..K-2] AND internal relays
        # (Terminal ext_names[-1] absorbs all global & channel-wise sign flips!).
        ext_names = [t.name for t in self.external_terminals]
        rel_names = [t.name for t in self.relay_terminals]
        # Note: sign-gauge breaking is valid over Z (squeeze_locked_z), not under modular wrap where +S != -S mod p^q!
        if self.break_channel_sym and squeeze_locked_z and self.custom_target is None and self.signal_amp != 0 and self.summands == 1 and not self.site_symmetric and self.coeff_domain == "ternary":
            gauge_terms = ext_names[:-1] + rel_names
            for tn in gauge_terms:
                D_tn = self.terminals[tn].channels
                S_tn = term_local_states[tn]
                for ch in range(D_tn):
                    if fast_native_z:
                        nz_ors = " ".join(
                            f"(or {tern_pn_map[var_ref(0, tn, ch, loc)][0]} {tern_pn_map[var_ref(0, tn, ch, loc)][1]})"
                            for loc in range(S_tn)
                        )
                        smt_lines.append(f"(assert (or {nz_ors}))" if S_tn > 1 else f"(assert {nz_ors})")
                        for loc in range(S_tn):
                            _, n_cur = tern_pn_map[var_ref(0, tn, ch, loc)]
                            if loc == 0:
                                smt_lines.append(f"(assert (not {n_cur}))")
                            else:
                                zeros_before = " ".join(
                                    f"(and (not {tern_pn_map[var_ref(0, tn, ch, pl)][0]}) (not {tern_pn_map[var_ref(0, tn, ch, pl)][1]}))"
                                    for pl in range(loc)
                                )
                                pref = zeros_before if loc == 1 else f"(and {zeros_before})"
                                smt_lines.append(f"(assert (=> {pref} (not {n_cur})))")
                    else:
                        nz_ors = " ".join(f"(not (= {var_ref(0, tn, ch, loc)} {zero_bv}))" for loc in range(S_tn))
                        smt_lines.append(f"(assert (or {nz_ors}))" if S_tn > 1 else f"(assert {nz_ors})")
                        for loc in range(S_tn):
                            if loc == 0:
                                smt_lines.append(f"(assert (not (= {var_ref(0, tn, ch, 0)} {neg1_bv})))")
                            else:
                                zeros_before = " ".join(f"(= {var_ref(0, tn, ch, p_l)} {zero_bv})" for p_l in range(loc))
                                pref = zeros_before if loc == 1 else f"(and {zeros_before})"
                                smt_lines.append(f"(assert (=> {pref} (not (= {var_ref(0, tn, ch, loc)} {neg1_bv}))))")

        if self.break_channel_sym and self.custom_target is None and self.summands == 1:
            tn0 = ext_names[0]
            D0 = self.terminals[tn0].channels
            S0 = term_local_states[tn0]
            row_vecs = []
            for ch in range(D0):
                expr = var_ref(0, tn0, ch, 0)
                for loc in range(1, S0):
                    expr = f"(concat {expr} {var_ref(0, tn0, ch, loc)})"
                row_vecs.append(expr)
            for ch in range(D0 - 1):
                smt_lines.append(f"(assert (bvult {row_vecs[ch]} {row_vecs[ch+1]}))")

        # Multi-summand (rank-m) symmetry breaking:
        # 1. Odd-unit gauge normalization in Z/2^qZ full_ring (first odd entry on terminals 0..K-2 fixed to 1).
        # 2. Lexicographic ordering across summands s = 0 .. m-1 (universally sound for all targets & rings).
        if self.break_channel_sym and self.summands > 1 and not self.site_symmetric:
            if native_pow2_mod and len(self.links) == 0 and len(ext_names) >= 2:
                for s in range(self.summands):
                    for tn in ext_names[:-1]:
                        D_tn = self.terminals[tn].channels
                        for ch in range(D_tn):
                            cur_v = var_ref(s, tn, ch, 0)
                            cur_odd = f"(= ((_ extract 0 0) {cur_v}) #b1)"
                            if ch == 0:
                                smt_lines.append(f"(assert (=> {cur_odd} (= {cur_v} {one_bv})))")
                            else:
                                prev_evens = " ".join(
                                    f"(= ((_ extract 0 0) {var_ref(s, tn, pc, 0)}) #b0)" for pc in range(ch)
                                )
                                cond = f"(and {prev_evens} {cur_odd})"
                                smt_lines.append(f"(assert (=> {cond} (= {cur_v} {one_bv})))")

            s_vecs: List[str] = []
            for s in range(self.summands):
                s_atoms: List[str] = []
                for tn in active_t_names:
                    D_tn = self.terminals[tn].channels
                    S_tn = term_local_states[tn]
                    for ch in range(D_tn):
                        for loc in range(S_tn):
                            s_atoms.append(var_ref(s, tn, ch, loc))
                expr = s_atoms[0]
                for nxt_a in s_atoms[1:]:
                    expr = f"(concat {expr} {nxt_a})"
                s_vecs.append(expr)
            for s in range(self.summands - 1):
                smt_lines.append(f"(assert (bvule {s_vecs[s]} {s_vecs[s+1]}))")

        # ====================================================================
        # GREEDY EINSUM INTERMEDIATE TENSOR CONTRACTION LOWERING
        # Axis IDs:
        #   ("ext", ext_pos) for external terminals (0 .. len(ext_names)-1)
        #   ("lnk", l_idx)   for wire/hub links (0 .. len(self.links)-1)
        # ====================================================================
        ext_pos_of = {tn: idx for idx, tn in enumerate(ext_names)}
        axis_dim: Dict[Tuple[str, int], int] = {}
        for idx, tn in enumerate(ext_names):
            axis_dim[("ext", idx)] = self.terminals[tn].channels
        for l_idx, lk in enumerate(self.links):
            axis_dim[("lnk", l_idx)] = lk.states

        tmp_counter = [0]

        def fresh_sym(prefix: str) -> str:
            tmp_counter[0] += 1
            return f"{prefix}_{tmp_counter[0]}"

        def balanced_bvadd(terms: List[str]) -> str:
            if not terms:
                return zero_bv
            layer = list(terms)
            while len(layer) > 1:
                layer = [
                    f"(bvadd {layer[i]} {layer[i+1]})" if i + 1 < len(layer) else layer[i]
                    for i in range(0, len(layer), 2)
                ]
            return layer[0]

        # Cell representation:
        #   ("tern", p_sym, n_sym)  -- 2-bit ternary value in {-1, 0, +1}
        #   ("bv", bv_sym)          -- W-bit BitVec symbol
        Cell = Tuple[str, ...]

        def mul_cells_to_bv(c1: Cell, c2: Cell) -> str:
            if c1[0] == "tern" and c2[0] == "tern":
                _, p1, n1 = c1
                _, p2, n2 = c2
                pos_e = f"(or (and {p1} {p2}) (and {n1} {n2}))"
                neg_e = f"(or (and {p1} {n2}) (and {n1} {p2}))"
                return f"(ite {pos_e} {one_bv} (ite {neg_e} {neg1_bv} {zero_bv}))"
            if c1[0] == "tern" and c2[0] == "bv":
                _, p1, n1 = c1
                b2 = c2[1]
                return f"(ite {p1} {b2} (ite {n1} (bvneg {b2}) {zero_bv}))"
            if c1[0] == "bv" and c2[0] == "tern":
                b1 = c1[1]
                _, p2, n2 = c2
                return f"(ite {p2} {b1} (ite {n2} (bvneg {b1}) {zero_bv}))"
            return f"(bvmul {c1[1]} {c2[1]})"

        def mul_cells_single(c1: Cell, c2: Cell) -> Cell:
            if c1[0] == "tern" and c2[0] == "tern":
                _, p1, n1 = c1
                _, p2, n2 = c2
                ps = fresh_sym("tp")
                ns = fresh_sym("tn")
                smt_lines.append(f"(define-fun {ps} () Bool (or (and {p1} {p2}) (and {n1} {n2})))")
                smt_lines.append(f"(define-fun {ns} () Bool (or (and {p1} {n2}) (and {n1} {p2})))")
                return ("tern", ps, ns)
            expr = mul_cells_to_bv(c1, c2)
            bs = fresh_sym("tb")
            smt_lines.append(f"(define-fun {bs} () (_ BitVec {W}) {expr})")
            return ("bv", bs)

        def cell_to_bv_expr(c: Cell) -> str:
            if c[0] == "tern":
                return f"(ite {c[1]} {one_bv} (ite {c[2]} {neg1_bv} {zero_bv}))"
            return c[1]

        def sum_out_axes(
            axes: Tuple[Tuple[str, int], ...],
            data: Dict[Tuple[int, ...], Cell],
            drop_set: set,
        ) -> Tuple[Tuple[Tuple[str, int], ...], Dict[Tuple[int, ...], Cell]]:
            if not drop_set:
                return axes, data
            keep_positions = [i for i, ax in enumerate(axes) if ax not in drop_set]
            drop_positions = [i for i, ax in enumerate(axes) if ax in drop_set]
            out_axes = tuple(axes[i] for i in keep_positions)
            keep_ranges = [range(axis_dim[axes[i]]) for i in keep_positions]
            drop_ranges = [range(axis_dim[axes[i]]) for i in drop_positions]
            new_data: Dict[Tuple[int, ...], Cell] = {}
            idx_buf = [0] * len(axes)
            for k_tup in itertools.product(*keep_ranges):
                for pos, val in zip(keep_positions, k_tup):
                    idx_buf[pos] = val
                terms: List[str] = []
                raw_cells: List[Cell] = []
                for d_tup in itertools.product(*drop_ranges):
                    for pos, val in zip(drop_positions, d_tup):
                        idx_buf[pos] = val
                    raw_cells.append(data[tuple(idx_buf)])
                if len(raw_cells) == 1:
                    new_data[k_tup] = raw_cells[0]
                else:
                    for rc in raw_cells:
                        terms.append(cell_to_bv_expr(rc))
                    bs = fresh_sym("ts")
                    smt_lines.append(f"(define-fun {bs} () (_ BitVec {W}) {balanced_bvadd(terms)})")
                    new_data[k_tup] = ("bv", bs)
            return out_axes, new_data

        # Contract each summand independently into shape (ext_0, ..., ext_{K-1})
        target_ext_axes = tuple(("ext", i) for i in range(len(ext_names)))
        summand_tensors: List[Dict[Tuple[int, ...], Cell]] = []

        for s in range(self.summands):
            factors: List[Tuple[Tuple[Tuple[str, int], ...], Dict[Tuple[int, ...], Cell]]] = []
            for tn in t_names:
                inc_links = term_incident[tn]
                unique_l_idxs = []
                for l_idx, _ in inc_links:
                    if l_idx not in unique_l_idxs:
                        unique_l_idxs.append(l_idx)
                f_axes_list: List[Tuple[str, int]] = []
                if not self.terminals[tn].is_relay:
                    f_axes_list.append(("ext", ext_pos_of[tn]))
                for l_idx in unique_l_idxs:
                    f_axes_list.append(("lnk", l_idx))
                f_axes = tuple(f_axes_list)

                f_ranges = [range(axis_dim[ax]) for ax in f_axes]
                f_data: Dict[Tuple[int, ...], Cell] = {}
                for coord in itertools.product(*f_ranges):
                    ax_val = dict(zip(f_axes, coord))
                    ch_val = ax_val[("ext", ext_pos_of[tn])] if not self.terminals[tn].is_relay else 0
                    loc_idx = 0
                    for l_idx, st in inc_links:
                        loc_idx = loc_idx * st + ax_val[("lnk", l_idx)]
                    vname = var_ref(s, tn, ch_val, loc_idx)
                    if fast_native_z and self.coeff_domain == "ternary":
                        pm, nm = tern_pn_map[vname]
                        f_data[coord] = ("tern", pm, nm)
                    else:
                        f_data[coord] = ("bv", vname)
                factors.append((f_axes, f_data))

            # Immediate reduction of any link axes appearing in only 1 factor
            def reduce_isolated_links(
                flist: List[Tuple[Tuple[Tuple[str, int], ...], Dict[Tuple[int, ...], Cell]]]
            ) -> List[Tuple[Tuple[Tuple[str, int], ...], Dict[Tuple[int, ...], Cell]]]:
                counts: Dict[Tuple[str, int], int] = {}
                for fax, _ in flist:
                    for ax in fax:
                        if ax[0] == "lnk":
                            counts[ax] = counts.get(ax, 0) + 1
                updated = []
                for fax, fdat in flist:
                    iso = {ax for ax in fax if ax[0] == "lnk" and counts.get(ax, 0) == 1}
                    updated.append(sum_out_axes(fax, fdat, iso))
                return updated

            factors = reduce_isolated_links(factors)

            # Greedy pairwise contraction minimizing (total_mul_ops, output_entries, -num_contracted_links)
            while len(factors) > 1:
                best_pair = (0, 1)
                best_score = (float("inf"), float("inf"), 0)
                n_f = len(factors)
                for i in range(n_f):
                    ax_i = set(factors[i][0])
                    for j in range(i + 1, n_f):
                        ax_j = set(factors[j][0])
                        union_axes = list(factors[i][0]) + [a for a in factors[j][0] if a not in ax_i]
                        other_axes = set()
                        for m_idx in range(n_f):
                            if m_idx != i and m_idx != j:
                                other_axes.update(factors[m_idx][0])
                        sum_links = {a for a in union_axes if a[0] == "lnk" and a not in other_axes}
                        mul_ops = 1
                        for a in union_axes:
                            mul_ops *= axis_dim[a]
                        out_sz = 1
                        for a in union_axes:
                            if a not in sum_links:
                                out_sz *= axis_dim[a]
                        shared_cnt = len(ax_i & ax_j)
                        # Prefer pairs that actually share links before outer products!
                        outer_penalty = 0 if shared_cnt > 0 else 1
                        score = (outer_penalty, mul_ops, out_sz, -len(sum_links))
                        if score < best_score:
                            best_score = score
                            best_pair = (i, j)

                i, j = best_pair
                fax_a, fdat_a = factors[i]
                fax_b, fdat_b = factors[j]
                set_a = set(fax_a)
                union_axes = list(fax_a) + [a for a in fax_b if a not in set_a]
                other_axes = set()
                for m_idx in range(len(factors)):
                    if m_idx != i and m_idx != j:
                        other_axes.update(factors[m_idx][0])
                sum_links = {a for a in union_axes if a[0] == "lnk" and a not in other_axes}
                out_axes = tuple(a for a in union_axes if a not in sum_links)

                pos_in_union = {a: idx for idx, a in enumerate(union_axes)}
                a_pos = [pos_in_union[a] for a in fax_a]
                b_pos = [pos_in_union[a] for a in fax_b]
                out_pos = [pos_in_union[a] for a in out_axes]
                sum_axes_list = [a for a in union_axes if a in sum_links]
                sum_pos = [pos_in_union[a] for a in sum_axes_list]

                out_ranges = [range(axis_dim[a]) for a in out_axes]
                sum_ranges = [range(axis_dim[a]) for a in sum_axes_list]
                new_data: Dict[Tuple[int, ...], Cell] = {}
                u_buf = [0] * len(union_axes)

                for o_tup in itertools.product(*out_ranges):
                    for p_u, val in zip(out_pos, o_tup):
                        u_buf[p_u] = val
                    if not sum_axes_list:
                        ca = fdat_a[tuple(u_buf[p] for p in a_pos)]
                        cb = fdat_b[tuple(u_buf[p] for p in b_pos)]
                        new_data[o_tup] = mul_cells_single(ca, cb)
                    else:
                        s_tuples = list(itertools.product(*sum_ranges))
                        if len(s_tuples) == 1:
                            for p_u, val in zip(sum_pos, s_tuples[0]):
                                u_buf[p_u] = val
                            ca = fdat_a[tuple(u_buf[p] for p in a_pos)]
                            cb = fdat_b[tuple(u_buf[p] for p in b_pos)]
                            new_data[o_tup] = mul_cells_single(ca, cb)
                        else:
                            prod_terms: List[str] = []
                            for s_tup in s_tuples:
                                for p_u, val in zip(sum_pos, s_tup):
                                    u_buf[p_u] = val
                                ca = fdat_a[tuple(u_buf[p] for p in a_pos)]
                                cb = fdat_b[tuple(u_buf[p] for p in b_pos)]
                                prod_terms.append(mul_cells_to_bv(ca, cb))
                            bs = fresh_sym("tc")
                            smt_lines.append(f"(define-fun {bs} () (_ BitVec {W}) {balanced_bvadd(prod_terms)})")
                            new_data[o_tup] = ("bv", bs)

                next_factors = [factors[m_idx] for m_idx in range(len(factors)) if m_idx not in (i, j)]
                next_factors.append((out_axes, new_data))
                factors = next_factors

            final_axes, final_data = factors[0]
            # Permute axes into canonical external order target_ext_axes
            perm = [final_axes.index(ax) for ax in target_ext_axes]
            canon_data: Dict[Tuple[int, ...], Cell] = {}
            for coord, cell in final_data.items():
                canon_coord = tuple(coord[p] for p in range(len(final_axes)))
                # Wait: coord[perm[k]] gives value of target_ext_axes[k]
                canon_key = tuple(coord[idx_in_final] for idx_in_final in perm)
                canon_data[canon_key] = cell
                _ = canon_coord
            summand_tensors.append(canon_data)

        ext_chan_ranges = [range(self.terminals[tn].channels) for tn in ext_names]
        mod_bv = bv(mod)

        for ext_idx in itertools.product(*ext_chan_ranges):
            s_exprs = [cell_to_bv_expr(st_map[ext_idx]) for st_map in summand_tensors]
            sum_expr = balanced_bvadd(s_exprs)
            res_name = "acc_" + "_".join(str(x) for x in ext_idx)
            tgt = self.ext_target_val(ext_idx)

            if squeeze_locked_z:
                smt_lines.append(f"(define-fun {res_name} () (_ BitVec {W}) {sum_expr})")
                if tgt == 0 and self.archimedean_l_inf > 0:
                    smt_lines.append(f"(assert (bvsge {res_name} {bv(-self.archimedean_l_inf)}))")
                    smt_lines.append(f"(assert (bvsle {res_name} {bv(self.archimedean_l_inf)}))")
                else:
                    smt_lines.append(f"(assert (= {res_name} {bv(tgt)}))")
            elif enum_wrap_z:
                smt_lines.append(f"(define-fun {res_name} () (_ BitVec {W}) {sum_expr})")
                tol = self.archimedean_l_inf if tgt == 0 else 0
                allowed_z = [
                    zv for zv in range(-max_z_int, max_z_int + 1)
                    if min((tgt - zv) % mod, (zv - tgt) % mod) <= tol
                ]
                if not allowed_z:
                    smt_lines.append("(assert false)")
                elif len(allowed_z) == 1:
                    smt_lines.append(f"(assert (= {res_name} {bv(allowed_z[0])}))")
                else:
                    smt_lines.append("(assert (or " + " ".join(f"(= {res_name} {bv(zv)})" for zv in allowed_z) + "))")
            else:
                if native_pow2_mod:
                    smt_lines.append(f"(define-fun {res_name} () (_ BitVec {W}) {sum_expr})")
                else:
                    smt_lines.append(f"(define-fun {res_name} () (_ BitVec {W}) (bvurem {sum_expr} {mod_bv}))")
                if tgt == 0 and self.archimedean_l_inf > 0:
                    allowed = sorted({(-lv) % mod for lv in range(-self.archimedean_l_inf, self.archimedean_l_inf + 1)})
                else:
                    allowed = [tgt % mod]
                if len(allowed) == 1:
                    smt_lines.append(f"(assert (= {res_name} {bv(allowed[0])}))")
                else:
                    smt_lines.append("(assert (or " + " ".join(f"(= {res_name} {bv(a)})" for a in allowed) + "))")

        smt_lines.append("(check-sat)")
        if var_names:
            smt_lines.append("(get-value (" + " ".join(var_names) + "))")

        with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as tf:
            smt_path = tf.name
            tf.write("\n".join(smt_lines) + "\n")

        t0 = time.time()
        timed_out = False
        try:
            proc = subprocess.run(
                [bitwuzla_bin, smt_path],
                capture_output=True,
                text=True,
                timeout=self.timeout_sec,
            )
            elapsed = time.time() - t0
            out = proc.stdout.strip()
        except subprocess.TimeoutExpired:
            elapsed = time.time() - t0
            out = ""
            timed_out = True
        finally:
            if os.path.exists(smt_path):
                os.remove(smt_path)

        first_line = "timeout" if timed_out else (out.splitlines()[0].strip() if out else "unknown")
        if first_line == "unsat":
            print(f"  -> BITWUZLA VERDICT ({elapsed:.3f}s): UNSAT — ATG Barrier Held Firm!")
            return {"status": "UNSAT", "elapsed": elapsed}
        if first_line != "sat":
            print(f"  -> BITWUZLA VERDICT ({elapsed:.3f}s): TIMEOUT ({self.timeout_sec}s cap)")
            return {"status": "TIMEOUT", "elapsed": elapsed}

        val_map: Dict[str, int] = {}
        for m in re.finditer(r"\((L_\d+_[A-Za-z0-9_]+)\s+(#b[01]+|#x[0-9a-fA-F]+)\)", out):
            k_var, lit = m.group(1), m.group(2)
            raw_v = int(lit[2:], 2) if lit.startswith("#b") else int(lit[2:], 16)
            if self.coeff_domain == "ternary" and raw_v == neg1_val:
                val_map[k_var] = -1
            else:
                val_map[k_var] = raw_v

        # Independent exact Python audit (also factorized via numpy-free einsum so large trees audit in <1ms!)
        def eval_exact_tensor_python() -> Dict[Tuple[int, ...], int]:
            acc_tot: Dict[Tuple[int, ...], int] = {
                e_idx: 0 for e_idx in itertools.product(*ext_chan_ranges)
            }
            for s in range(self.summands):
                pfactors: List[Tuple[Tuple[Tuple[str, int], ...], Dict[Tuple[int, ...], int]]] = []
                for tn in t_names:
                    inc_links = term_incident[tn]
                    unique_l = []
                    for l_idx, _ in inc_links:
                        if l_idx not in unique_l:
                            unique_l.append(l_idx)
                    fax_list: List[Tuple[str, int]] = []
                    if not self.terminals[tn].is_relay:
                        fax_list.append(("ext", ext_pos_of[tn]))
                    for l_idx in unique_l:
                        fax_list.append(("lnk", l_idx))
                    fax = tuple(fax_list)
                    fdat: Dict[Tuple[int, ...], int] = {}
                    for coord in itertools.product(*(range(axis_dim[ax]) for ax in fax)):
                        ax_v = dict(zip(fax, coord))
                        ch_v = ax_v[("ext", ext_pos_of[tn])] if not self.terminals[tn].is_relay else 0
                        loc_i = 0
                        for l_idx, st in inc_links:
                            loc_i = loc_i * st + ax_v[("lnk", l_idx)]
                        fdat[coord] = val_map[var_ref(s, tn, ch_v, loc_i)]
                    # Collapse any isolated links on single factor
                    pfactors.append((fax, fdat))

                # Collapse isolated links
                lcounts: Dict[Tuple[str, int], int] = {}
                for fax, _ in pfactors:
                    for ax in fax:
                        if ax[0] == "lnk":
                            lcounts[ax] = lcounts.get(ax, 0) + 1
                upd_pf = []
                for fax, fdat in pfactors:
                    iso = {ax for ax in fax if ax[0] == "lnk" and lcounts.get(ax, 0) == 1}
                    if not iso:
                        upd_pf.append((fax, fdat))
                    else:
                        keep_p = [i for i, a in enumerate(fax) if a not in iso]
                        nd: Dict[Tuple[int, ...], int] = {}
                        for coord, v in fdat.items():
                            kt = tuple(coord[i] for i in keep_p)
                            nd[kt] = nd.get(kt, 0) + v
                        upd_pf.append((tuple(fax[i] for i in keep_p), nd))
                pfactors = upd_pf

                while len(pfactors) > 1:
                    best_p = (0, 1)
                    best_sc = (float("inf"), float("inf"))
                    nf = len(pfactors)
                    for i in range(nf):
                        ai = set(pfactors[i][0])
                        for j in range(i + 1, nf):
                            aj = set(pfactors[j][0])
                            u_ax = list(pfactors[i][0]) + [a for a in pfactors[j][0] if a not in ai]
                            ops = 1
                            for a in u_ax:
                                ops *= axis_dim[a]
                            sc = (0 if (ai & aj) else 1, ops)
                            if sc < best_sc:
                                best_sc = sc
                                best_p = (i, j)
                    i, j = best_p
                    fa, da = pfactors[i]
                    fb, db = pfactors[j]
                    sa = set(fa)
                    u_ax = list(fa) + [a for a in fb if a not in sa]
                    oth = set()
                    for m_i in range(nf):
                        if m_i not in (i, j):
                            oth.update(pfactors[m_i][0])
                    s_lnks = {a for a in u_ax if a[0] == "lnk" and a not in oth}
                    o_ax = tuple(a for a in u_ax if a not in s_lnks)
                    p_u = {a: idx for idx, a in enumerate(u_ax)}
                    ap = [p_u[a] for a in fa]
                    bp = [p_u[a] for a in fb]
                    op = [p_u[a] for a in o_ax]
                    nd = {ot: 0 for ot in itertools.product(*(range(axis_dim[a]) for a in o_ax))}
                    for u_tup in itertools.product(*(range(axis_dim[a]) for a in u_ax)):
                        ot = tuple(u_tup[p] for p in op)
                        nd[ot] += da[tuple(u_tup[p] for p in ap)] * db[tuple(u_tup[p] for p in bp)]
                    pfactors = [pfactors[m_i] for m_i in range(nf) if m_i not in (i, j)] + [(o_ax, nd)]

                fin_ax, fin_d = pfactors[0]
                perm = [fin_ax.index(ax) for ax in target_ext_axes]
                for coord, v in fin_d.items():
                    ek = tuple(coord[idx_f] for idx_f in perm)
                    acc_tot[ek] += v
            return acc_tot

        z_tensor = eval_exact_tensor_python()
        used_g_wrap = False
        max_abs_g = 0
        max_abs_l = 0
        diag_z = []
        off_hist: Dict[int, int] = {}

        for ext_idx in itertools.product(*ext_chan_ranges):
            z_true = z_tensor[ext_idx]
            tgt = self.ext_target_val(ext_idx)
            diff = tgt - z_true
            k_wrap = 0 if squeeze_locked_z else round(diff / float(mod))
            g_val = k_wrap * mod
            l_val = diff - g_val
            if g_val != 0:
                used_g_wrap = True
                max_abs_g = max(max_abs_g, abs(g_val))
            max_abs_l = max(max_abs_l, abs(l_val))
            if len(set(ext_idx)) == 1:
                diag_z.append(z_true)
            else:
                off_hist[z_true] = off_hist.get(z_true, 0) + 1

        assert max_abs_l <= self.archimedean_l_inf, f"Audit failed: max |L| = {max_abs_l} > {self.archimedean_l_inf}"

        print(f"  -> BITWUZLA VERDICT ({elapsed:.3f}s): SAT WITNESS DISCOVERED!")
        print(f"     [Adelic Two-Error Audit: Y = Z + G + L]")
        print(f"       Unwrapped Diagonal Z : {diag_z}")
        if off_hist:
            h_str = ", ".join(f"{k:+d}:{off_hist[k]}" for k in sorted(off_hist))
            print(f"       Off-Diagonal Z Hist  : {h_str}")
        print(f"       p-adic Wrap Error G  : {'ACTIVE (max |G|=' + str(max_abs_g) + ', cheated mod ' + str(mod) + '!)' if used_g_wrap else 'ZERO (G == 0 everywhere — True Integer Circuit!)'}")
        print(f"       Archimedean Error L  : max |L| = {max_abs_l}")
        if self.relay_terminals and self.summands == 1:
            for r_t in self.relay_terminals:
                rn = r_t.name
                s_loc = term_local_states[rn]
                r_vec = [val_map[var_ref(0, rn, 0, loc)] for loc in range(s_loc)]
                nz = sum(1 for x in r_vec if x != 0)
                print(f"       Relay '{rn}' Gate ({s_loc} states, {nz} active): {r_vec}")
        return {
            "status": "SAT",
            "elapsed": elapsed,
            "diag_z": diag_z,
            "used_g_wrap": used_g_wrap,
            "max_abs_g": max_abs_g,
            "max_abs_l": max_abs_l,
            "val_map": val_map,
        }


# ============================================================================
# 3. MINI `.atg` DSL PARSER
# ============================================================================
def parse_atg_file(text: str) -> List[ATGNetwork]:
    nets: List[ATGNetwork] = []
    clean = "\n".join(line.split("//")[0] for line in text.splitlines())
    for blk in re.finditer(r"network\s+([A-Za-z0-9_]+)\s*\{([^}]*)\}", clean, re.DOTALL):
        name, body = blk.group(1), blk.group(2)
        net = ATGNetwork(name=name)
        custom: Dict[Tuple[int, ...], int] = {}
        for raw_stmt in body.split(";"):
            stmt = raw_stmt.strip()
            if not stmt:
                continue
            m_rel = re.match(r"relay\s+([A-Za-z0-9_]+)\s*@\s*\(\s*([^,]+)\s*,\s*(.+)\s*\)\s*$", stmt)
            if m_rel:
                rn, xs, ys = m_rel.groups()
                net.add_relay(rn, float(eval(xs, {"sqrt": math.sqrt, "cos": math.cos, "sin": math.sin, "pi": math.pi})),
                              float(eval(ys, {"sqrt": math.sqrt, "cos": math.cos, "sin": math.sin, "pi": math.pi})))
                continue
            m_term = re.match(r"terminal\s+([A-Za-z0-9_]+)\s*\(\s*(\d+)\s*\)\s*@\s*\(\s*([^,]+)\s*,\s*(.+)\s*\)\s*$", stmt)
            if m_term:
                tn, d_s, xs, ys = m_term.groups()
                net.add_terminal(tn, int(d_s),
                                 float(eval(xs, {"sqrt": math.sqrt, "cos": math.cos, "sin": math.sin, "pi": math.pi})),
                                 float(eval(ys, {"sqrt": math.sqrt, "cos": math.cos, "sin": math.sin, "pi": math.pi})))
                continue
            m_link = re.match(r"(?:wire|hub)\s+([A-Za-z0-9_]+)\s*\(\s*([^)]+)\s*\)", stmt)
            if m_link:
                lnm, args_s = m_link.groups()
                parts = [p.strip() for p in args_s.split(",")]
                st_part = [p for p in parts if p.startswith("states=")]
                eps = [p for p in parts if not p.startswith("states=")]
                st_val = int(st_part[0].split("=")[1]) if st_part else 2
                net.add_link(lnm, eps, st_val)
                continue
            m_ent = re.match(r"entry\s*\(\s*([^)]+)\s*\)\s*=\s*(-?\d+)", stmt)
            if m_ent:
                coords = tuple(int(x.strip()) for x in m_ent.group(1).split(","))
                custom[coords] = int(m_ent.group(2))
                continue
            m_kv = re.match(r"([A-Za-z0-9_]+)\s*=\s*([A-Za-z0-9_.-]+)", stmt)
            if m_kv:
                k, v = m_kv.groups()
                if k == "prime": net.prime = int(v)
                elif k == "exponent": net.exponent = int(v)
                elif k == "summands": net.summands = int(v)
                elif k == "domain": net.coeff_domain = v
                elif k == "signal": net.signal_amp = int(v)
                elif k == "l_inf": net.archimedean_l_inf = int(v)
                elif k == "timeout": net.timeout_sec = int(v)
                elif k == "backend": net.backend = v
                elif k == "site_symmetric": net.site_symmetric = (v.lower() == "true")
                elif k == "break_sym": net.break_channel_sym = (v.lower() == "true")
        if custom:
            net.custom_target = custom
        nets.append(net)
    return nets


if __name__ == "__main__":
    if len(sys.argv) > 1:
        for path in sys.argv[1:]:
            for net in parse_atg_file(open(path).read()):
                net.print_ledger()
                net.solve()
    else:
        print("Usage: atgc.py <spec.atg>")

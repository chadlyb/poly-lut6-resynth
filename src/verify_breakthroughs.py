#!/usr/bin/env python3
"""
Verify & Audit the Exact Breakthroughs (Apple M5 Max):
1. Parse Yosys `stat` output accurately (all gate counts + depth) AND 100% truth-table verify
   m = 0, 1, 2 over Z/4Z, Z/8Z, Z/16Z on GIFT-64, SKINNY-64, PRESENT, AES GF(16)^-1, and PRINCE!
2. Audit exact L_inf and Frobenius^2 Pareto frontier for m = 4, 5, 6 approximate <2,2,2> MatMul
   (testing S = 4, |L| <= 1 and minimum L1/Frob^2 error at m = 6 vs Karppa-Kaski 2019).
3. Test an 8-input / multi-bit arithmetic-Boolean benchmark (e.g. 4-bit Popcount / Majority /
   AES Canright GF(2^4) Multiplier + Inverter) in Yosys+ABC: Behavioral vs ATG 2-adic decomposition!
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

BITWUZLA = shutil.which("bitwuzla") or os.path.expanduser("~/oss-cad-suite/bin/bitwuzla")
YOSYS    = shutil.which("yosys") or os.path.expanduser("~/oss-cad-suite/bin/yosys")

SBOXES_4BIT = {
    "GIFT_64":      [0x1, 0xa, 0x4, 0xc, 0x6, 0xf, 0x3, 0x9, 0x2, 0xd, 0xb, 0x7, 0x5, 0x0, 0x8, 0xe],
    "SKINNY_64":    [0xc, 0x6, 0x9, 0x0, 0x1, 0xa, 0x2, 0xb, 0x3, 0x8, 0x5, 0xd, 0x4, 0xe, 0x7, 0xf],
    "PRESENT":      [0xc, 0x5, 0x6, 0xb, 0x9, 0x0, 0xa, 0xd, 0x3, 0xe, 0xf, 0x8, 0x4, 0x7, 0x1, 0x2],
    "AES_GF16_INV": [0x0, 0x1, 0x9, 0xe, 0xd, 0xb, 0x7, 0x6, 0xf, 0x2, 0xc, 0x5, 0xa, 0x4, 0x3, 0x8],
    "PRINCE_SB":    [0xb, 0xf, 0x3, 0x2, 0xa, 0xc, 0x9, 0x1, 0x6, 0x7, 0x8, 0x0, 0xe, 0x5, 0xd, 0x4],
}


def run_smt(smt_text, timeout_s=20):
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as tf:
        sp = tf.name
        tf.write(smt_text)
    t0 = time.time()
    try:
        proc = subprocess.run([BITWUZLA, sp], capture_output=True, text=True, timeout=timeout_s)
        el = time.time() - t0
        out = proc.stdout.strip()
        st = out.splitlines()[0].strip() if out else "unknown"
    except subprocess.TimeoutExpired:
        el = time.time() - t0
        out = ""
        st = "timeout"
    finally:
        if os.path.exists(sp):
            os.remove(sp)
    return st, el, out


def yosys_audit(verilog_src, label, dump_raw_once=False):
    with tempfile.NamedTemporaryFile("w", suffix=".v", delete=False) as vf:
        vp = vf.name
        vf.write(verilog_src + "\n")
    results = {}
    for mode_name, abc_cmd in [
        ("AND_XOR", "abc -g AND,XOR"),
        ("CMOS_STD", "abc -g AND,NAND,OR,NOR,XOR,XNOR"),
    ]:
        ycmd = f"read_verilog {vp}; synth -flatten; {abc_cmd}; stat; ltp"
        yp = subprocess.run([YOSYS, "-p", ycmd], capture_output=True, text=True)
        if dump_raw_once and mode_name == "AND_XOR":
            for ln in yp.stdout.splitlines()[-25:]:
                print("      [RAW YOSYS]", ln)
        cells = {}
        ltp_len = "?"
        total_cells = 0
        for ln in yp.stdout.splitlines():
            # Match both `$_AND_  12` and `12  $_AND_`!
            m1 = re.search(r"(\$_[A-Z0-9]+_)\s+(\d+)", ln)
            m2 = re.search(r"(\d+)\s+(\$_[A-Z0-9]+_)", ln)
            if m1:
                cells[m1.group(1)] = int(m1.group(2))
            elif m2:
                cells[m2.group(2)] = int(m2.group(1))
            if "Longest topological path" in ln:
                ml = re.search(r"length=(\d+)", ln)
                if ml:
                    ltp_len = ml.group(1)
        total_cells = sum(cells.values())
        results[mode_name] = (total_cells, ltp_len, cells)
    os.remove(vp)
    ax_tot, ax_ltp, ax_c = results["AND_XOR"]
    cm_tot, cm_ltp, cm_c = results["CMOS_STD"]
    ax_and = ax_c.get("$_AND_", 0)
    ax_xor = ax_c.get("$_XOR_", 0)
    ax_not = ax_c.get("$_NOT_", 0)
    print(
        f"    [{label:35s}] AND/XOR: {ax_tot:2d}g (AND={ax_and:2d}, XOR={ax_xor:2d}, NOT={ax_not:1d}, dep={ax_ltp:>2s})"
        f" | CMOS: {cm_tot:2d}g (dep={cm_ltp:>2s}) {cm_c}",
        flush=True,
    )
    return results


def test_sbox_exact_and_yosys():
    print("\n" + "=" * 92)
    print("1. EXACT VERIFICATION & YOSYS/ABC GATE+DEPTH AUDIT OF 2-ADIC DEPTH-1 S-BOXES")
    print("=" * 92, flush=True)

    opt_gift = """
    module opt_gift64(input [3:0] x, output [3:0] y);
      wire s0 = x[0], s1 = x[1], s2 = x[2], s3 = x[3];
      wire t1 = s1 ^ (s0 & s2);
      wire t0 = s0 ^ (t1 & s3);
      wire t2 = s2 ^ (t0 | t1);
      wire t3 = s3 ^ t2;
      wire u1 = t1 ^ t3;
      wire u3 = ~t3;
      wire u2 = t2 ^ (t0 & u1);
      assign y = {t0, u2, u1, u3};
    endmodule
    """
    opt_skinny = """
    module opt_skinny64(input [3:0] x, output [3:0] y);
      wire x0 = x[0], x1 = x[1], x2 = x[2], x3 = x[3];
      wire y0_a = x0 ^ (~(x3 | x2));
      wire y3_a = x3 ^ (~(x2 | x1));
      wire y2_a = x2 ^ (~(x1 | y0_a));
      wire y1_a = x1 ^ (~(y0_a | y3_a));
      assign y = {y2_a, y1_a, y0_a, y3_a};
    endmodule
    """
    yosys_audit(opt_gift, "Published CHES17 Optimal GIFT-64", dump_raw_once=False)
    yosys_audit(opt_skinny, "Published CRYPTO16 Optimal SKINNY", dump_raw_once=False)

    for name, tbl in SBOXES_4BIT.items():
        print(f"\n  --- S-Box: {name} ---", flush=True)
        vlog_lut = [f"module lut_{name}(input [3:0] x, output reg [3:0] y);", "  always @(*) case (x)"]
        for x in range(16):
            vlog_lut.append(f"    4'd{x}: y = 4'd{tbl[x]};")
        vlog_lut += ["  endcase", "endmodule"]
        yosys_audit("\n".join(vlog_lut), f"{name} Behavioral LUT")

        # Test m=0 (pure modular carry threshold!), m=1, m=2 over Z/8Z, plus Z/4Z m=3,4 and Z/16Z m=0,1!
        configs = [
            ("Z/8Z m=0 (Pure Carry!)", 3, 0, False),
            ("Z/16Z m=0 (Pure Carry!)", 4, 0, False),
            ("Z/4Z m=3 (Depth-1)", 2, 3, False),
            ("Z/4Z m=4 (Depth-1)", 2, 4, False),
            ("Z/8Z m=1 (Depth-1)", 3, 1, False),
            ("Z/8Z m=1 SPARSE", 3, 1, True),
            ("Z/8Z m=2 SPARSE", 3, 2, True),
            ("Z/16Z m=1 (Depth-1)", 4, 1, False),
        ]
        for label, W, m_prods, sparse in configs:
            mod = 1 << W
            lines = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
            vnames = []
            for s in range(m_prods):
                for side in ["A", "B"]:
                    for i in range(5):
                        vn = f"{side}_{s}_{i}"
                        vnames.append(vn)
                        lines.append(f"(declare-const {vn} (_ BitVec {W}))")
                        if sparse and i < 4:
                            lines.append(f"(assert (or (= {vn} (_ bv0 {W})) (= {vn} (_ bv1 {W})) (= {vn} (_ bv{mod-1} {W}))))")
            if sparse and m_prods > 0:
                nz_terms = [f"(ite (= {side}_{s}_{i} (_ bv0 {W})) (_ bv0 5) (_ bv1 5))" for s in range(m_prods) for side in ["A", "B"] for i in range(4)]
                acc_nz = nz_terms[0]
                for nt in nz_terms[1:]:
                    acc_nz = f"(bvadd {acc_nz} {nt})"
                lim = 5 if m_prods == 1 else 8
                lines.append(f"(assert (bvule {acc_nz} (_ bv{lim} 5)))")

            for k in range(4):
                vn0 = f"C0_{k}"
                vnames.append(vn0)
                lines.append(f"(declare-const {vn0} (_ BitVec {W}))")
                for i in range(4):
                    vnl = f"D_{k}_{i}"
                    vnames.append(vnl)
                    lines.append(f"(declare-const {vnl} (_ BitVec {W}))")
                for s in range(m_prods):
                    vng = f"G_{k}_{s}"
                    vnames.append(vng)
                    lines.append(f"(declare-const {vng} (_ BitVec {W}))")

            for x in range(16):
                y = tbl[x]
                for s in range(m_prods):
                    la = [f"A_{s}_4"] + [f"A_{s}_{i}" for i in range(4) if (x >> i) & 1]
                    lb = [f"B_{s}_4"] + [f"B_{s}_{i}" for i in range(4) if (x >> i) & 1]
                    ea = la[0]
                    for t in la[1:]: ea = f"(bvadd {ea} {t})"
                    eb = lb[0]
                    for t in lb[1:]: eb = f"(bvadd {eb} {t})"
                    lines.append(f"(define-fun P_{x}_{s} () (_ BitVec {W}) (bvmul {ea} {eb}))")
                for k in range(4):
                    yb = (y >> k) & 1
                    ts = [f"C0_{k}"] + [f"D_{k}_{i}" for i in range(4) if (x >> i) & 1] + [f"(bvmul G_{k}_{s} P_{x}_{s})" for s in range(m_prods)]
                    layer = ts
                    while len(layer) > 1:
                        layer = [f"(bvadd {layer[i]} {layer[i+1]})" if i+1 < len(layer) else layer[i] for i in range(0, len(layer), 2)]
                    lines.append(f"(assert (= ((_ extract {W-1} {W-1}) {layer[0]}) #b{yb}))")

            lines.append("(check-sat)")
            if vnames:
                lines.append("(get-value (" + " ".join(vnames) + "))")
            st, el, out = run_smt("\n".join(lines) + "\n", timeout_s=12)
            if st != "sat":
                print(f"    [{label:35s}] -> {st.upper()} ({el:.3f}s)", flush=True)
                continue

            vm = {}
            for mm in re.finditer(r"\(([A-Za-z0-9_]+)\s+(#b[01]+|#x[0-9a-fA-F]+)\)", out):
                kv, lit = mm.group(1), mm.group(2)
                vm[kv] = int(lit[2:], 2) if lit.startswith("#b") else int(lit[2:], 16)

            # MANDATORY 16/16 PYTHON TRUTH-TABLE VERIFICATION!
            for x in range(16):
                xb = [(x >> i) & 1 for i in range(4)]
                ps = []
                for s in range(m_prods):
                    la = (vm[f"A_{s}_4"] + sum(vm[f"A_{s}_{i}"] * xb[i] for i in range(4))) % mod
                    lb = (vm[f"B_{s}_4"] + sum(vm[f"B_{s}_{i}"] * xb[i] for i in range(4))) % mod
                    ps.append((la * lb) % mod)
                got_y = 0
                for k in range(4):
                    acc = (vm[f"C0_{k}"] + sum(vm[f"D_{k}_{i}"] * xb[i] for i in range(4)) + sum(vm[f"G_{k}_{s}"] * ps[s] for s in range(m_prods))) % mod
                    got_y |= (((acc >> (W - 1)) & 1) << k)
                assert got_y == tbl[x], f"BUG on {name} {label} at x={x}: {got_y} != {tbl[x]}"

            vlog = ["module sbox_d1(input [3:0] x, output [3:0] y);"]
            for s in range(m_prods):
                la_t = [f"{W}'d{vm[f'A_{s}_4']}"] + [f"({W}'d{vm[f'A_{s}_{i}']} * {{ {W-1}'d0, x[{i}] }})" for i in range(4) if vm[f"A_{s}_{i}"] != 0]
                lb_t = [f"{W}'d{vm[f'B_{s}_4']}"] + [f"({W}'d{vm[f'B_{s}_{i}']} * {{ {W-1}'d0, x[{i}] }})" for i in range(4) if vm[f"B_{s}_{i}"] != 0]
                vlog.append(f"  wire [{W-1}:0] p_{s} = ({' + '.join(la_t)}) * ({' + '.join(lb_t)});")
            for k in range(4):
                acc_t = [f"{W}'d{vm[f'C0_{k}']}"]
                acc_t += [f"({W}'d{vm[f'D_{k}_{i}']} * {{ {W-1}'d0, x[{i}] }})" for i in range(4) if vm[f"D_{k}_{i}"] != 0]
                acc_t += [f"({W}'d{vm[f'G_{k}_{s}']} * p_{s})" for s in range(m_prods) if vm[f"G_{k}_{s}"] != 0]
                vlog.append(f"  wire [{W-1}:0] acc_{k} = {' + '.join(acc_t)};")
                vlog.append(f"  assign y[{k}] = acc_{k}[{W-1}];")
            vlog.append("endmodule")
            yosys_audit("\n".join(vlog), f"ATG {label} [VERIFIED]")


def test_approx_matmul_pareto():
    print("\n" + "=" * 92)
    print("2. APPROXIMATE <2,2,2> MATMUL PARETO FRONTIER (L_inf & FROBENIUS^2 vs KARPPA-KASKI 2019)")
    print("=" * 92, flush=True)
    # Direct standalone SMT check on <2,2,2> with ternary weights in {-1, 0, +1} and scale S,
    # minimizing L1 (= Frob^2 when errors are in {-1, 0, +1}!) and testing S=4, |L|<=1!
    tgt = set()
    for i in range(2):
        for k in range(2):
            for j in range(2):
                tgt.add((2*i + k, 2*k + j, 2*i + j))

    for m, S, linf, max_num_errs in [
        (6, 4, 1, 64),   # Can m=6 achieve L_inf <= 1/4 = 0.25?!
        (6, 3, 1, 64),   # m=6, L_inf <= 1/3 = 0.333
        (6, 3, 1, 20),   # Can m=6, S=3, |L|<=1 ALSO have <= 20 nonzero errors (Frob^2 <= 20/9 = 2.22)?
        (6, 2, 1, 12),   # Can m=6, S=2, |L|<=1 have <= 12 unit errors (Frob^2 <= 12/4 = 3.0)?
        (6, 2, 1, 8),    # Can m=6, S=2, |L|<=1 have <= 8 unit errors (Frob^2 <= 8/4 = 2.0)?
        (6, 2, 1, 6),    # Can m=6, S=2, |L|<=1 have <= 6 unit errors (Frob^2 <= 6/4 = 1.5, L_inf = 0.5 vs KK L_inf=1.0, Frob^2=2.0!)?
        (6, 2, 1, 4),    # Can m=6, S=2, |L|<=1 have <= 4 unit errors (Frob^2 <= 4/4 = 1.0 = THEORETICAL REAL RANK-6 BOUND!!)?
        (5, 3, 1, 64),   # Can m=5 achieve L_inf <= 1/3 = 0.333?!
        (4, 3, 1, 64),   # Can m=4 achieve L_inf <= 1/3 = 0.333?!
    ]:
        W = 6
        def bv(v): return f"(_ bv{v % (1 << W)} {W})"
        lines = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
        vnames = []
        for s in range(m):
            for leg in ["A", "B", "C"]:
                for idx in range(4):
                    p, n = f"P_{leg}_{s}_{idx}", f"N_{leg}_{s}_{idx}"
                    vnames += [p, n]
                    lines.append(f"(declare-const {p} Bool)")
                    lines.append(f"(declare-const {n} Bool)")
                    lines.append(f"(assert (not (and {p} {n})))")

        # Precompute AB_{s, i, j}
        for s in range(m):
            for i in range(4):
                for j in range(4):
                    lines.append(
                        f"(define-fun AB_{s}_{i}_{j} () (Pair Bool Bool) false)"
                    )
        # Wait: cleaner 2-bit ternary product!
        lines = [ln for ln in lines if "Pair Bool Bool" not in ln]
        for s in range(m):
            for i in range(4):
                for j in range(4):
                    lines.append(
                        f"(define-fun PAB_{s}_{i}_{j} () Bool (or (and P_A_{s}_{i} P_B_{s}_{j}) (and N_A_{s}_{i} N_B_{s}_{j})))"
                    )
                    lines.append(
                        f"(define-fun NAB_{s}_{i}_{j} () Bool (or (and P_A_{s}_{i} N_B_{s}_{j}) (and N_A_{s}_{i} P_B_{s}_{j})))"
                    )

        err_cnt_terms = []
        for i in range(4):
            for j in range(4):
                for k in range(4):
                    ts = []
                    for s in range(m):
                        pp = f"(or (and PAB_{s}_{i}_{j} P_C_{s}_{k}) (and NAB_{s}_{i}_{j} N_C_{s}_{k}))"
                        nn = f"(or (and PAB_{s}_{i}_{j} N_C_{s}_{k}) (and NAB_{s}_{i}_{j} P_C_{s}_{k}))"
                        ts.append(f"(ite {pp} {bv(1)} (ite {nn} {bv(-1)} {bv(0)}))")
                    layer = ts
                    while len(layer) > 1:
                        layer = [f"(bvadd {layer[u]} {layer[u+1]})" if u+1 < len(layer) else layer[u] for u in range(0, len(layer), 2)]
                    tval = S if (i, j, k) in tgt else 0
                    diff = f"(bvsub {layer[0]} {bv(tval)})"
                    lines.append(f"(define-fun D_{i}_{j}_{k} () (_ BitVec {W}) {diff})")
                    lines.append(f"(assert (and (bvsge D_{i}_{j}_{k} {bv(-linf)}) (bvsle D_{i}_{j}_{k} {bv(linf)})))")
                    err_cnt_terms.append(f"(ite (= D_{i}_{j}_{k} {bv(0)}) (_ bv0 7) (_ bv1 7))")

        if max_num_errs < 64:
            layer = err_cnt_terms
            while len(layer) > 1:
                layer = [f"(bvadd {layer[u]} {layer[u+1]})" if u+1 < len(layer) else layer[u] for u in range(0, len(layer), 2)]
            lines.append(f"(assert (bvule {layer[0]} (_ bv{max_num_errs} 7)))")

        lines.append("(check-sat)")
        if st_need_model := (max_num_errs <= 8 or (S == 3 and max_num_errs == 64)):
            lines.append("(get-value (" + " ".join(vnames) + "))")
        st, el, out = run_smt("\n".join(lines) + "\n", timeout_s=20)
        info = ""
        if st == "sat" and st_need_model:
            bm = {}
            for mm in re.finditer(r"\(([A-Za-z0-9_]+)\s+(true|false)\)", out):
                bm[mm.group(1)] = (mm.group(2) == "true")
            frob_sq = 0.0
            max_e = 0.0
            nz_e = 0
            for i in range(4):
                for j in range(4):
                    for k in range(4):
                        yv = 0
                        for s in range(m):
                            va = (1 if bm[f"P_A_{s}_{i}"] else 0) - (1 if bm[f"N_A_{s}_{i}"] else 0)
                            vb = (1 if bm[f"P_B_{s}_{j}"] else 0) - (1 if bm[f"N_B_{s}_{j}"] else 0)
                            vc = (1 if bm[f"P_C_{s}_{k}"] else 0) - (1 if bm[f"N_C_{s}_{k}"] else 0)
                            yv += va * vb * vc
                        tv = 1.0 if (i, j, k) in tgt else 0.0
                        e = abs(yv / float(S) - tv)
                        if e > 1e-9:
                            nz_e += 1
                        max_e = max(max_e, e)
                        frob_sq += e * e
            info = f" [VERIFIED: L_inf={max_e:.4f}, Frob^2={frob_sq:.4f}, nonzero_errs={nz_e}/64]"
        print(f"  [<2,2,2> Pareto] m={m}, S={S}, |L|<={linf}, max_errs<={max_num_errs:2d} -> {st.upper():7s} ({el:.3f}s){info}", flush=True)


if __name__ == "__main__":
    test_sbox_exact_and_yosys()
    test_approx_matmul_pareto()

#!/usr/bin/env python3
"""Quick 15-second check of exact S_max (minimum L_inf = 1/S) for m = 4, 5, 6 on <2,2,2>."""
import os, re, shutil, subprocess, tempfile, time

BITWUZLA = shutil.which("bitwuzla") or os.path.expanduser("~/oss-cad-suite/bin/bitwuzla")
tgt = {(2*i + k, 2*k + j, 2*i + j) for i in range(2) for k in range(2) for j in range(2)}

def test_ms(m, S, linf=1, tout=15):
    W = 6
    def bv(v): return f"(_ bv{v % (1 << W)} {W})"
    lines = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
    vnames = []
    for s in range(m):
        for leg in ["A", "B", "C"]:
            for idx in range(4):
                p, n = f"P_{leg}_{s}_{idx}", f"N_{leg}_{s}_{idx}"
                vnames += [p, n]
                lines += [f"(declare-const {p} Bool)", f"(declare-const {n} Bool)", f"(assert (not (and {p} {n})))"]
    for s in range(m):
        for i in range(4):
            for j in range(4):
                lines.append(f"(define-fun PAB_{s}_{i}_{j} () Bool (or (and P_A_{s}_{i} P_B_{s}_{j}) (and N_A_{s}_{i} N_B_{s}_{j})))")
                lines.append(f"(define-fun NAB_{s}_{i}_{j} () Bool (or (and P_A_{s}_{i} N_B_{s}_{j}) (and N_A_{s}_{i} P_B_{s}_{j})))")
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
                lines.append(f"(assert (and (bvsge {diff} {bv(-linf)}) (bvsle {diff} {bv(linf)})))")
    lines += ["(check-sat)", "(get-value (" + " ".join(vnames) + "))"]
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as tf:
        sp = tf.name; tf.write("\n".join(lines) + "\n")
    t0 = time.time()
    try:
        pr = subprocess.run([BITWUZLA, sp], capture_output=True, text=True, timeout=tout)
        el = time.time() - t0; out = pr.stdout.strip(); st = out.splitlines()[0].strip() if out else "unknown"
    except subprocess.TimeoutExpired:
        el = time.time() - t0; out = ""; st = "timeout"
    finally:
        if os.path.exists(sp): os.remove(sp)
    extra = ""
    if st == "sat":
        bm = {mm.group(1): (mm.group(2) == "true") for mm in re.finditer(r"\(([A-Za-z0-9_]+)\s+(true|false)\)", out)}
        frob = 0.0; maxe = 0.0
        for i in range(4):
            for j in range(4):
                for k in range(4):
                    yv = sum(((1 if bm[f"P_A_{s}_{i}"] else 0)-(1 if bm[f"N_A_{s}_{i}"] else 0)) *
                             ((1 if bm[f"P_B_{s}_{j}"] else 0)-(1 if bm[f"N_B_{s}_{j}"] else 0)) *
                             ((1 if bm[f"P_C_{s}_{k}"] else 0)-(1 if bm[f"N_C_{s}_{k}"] else 0)) for s in range(m))
                    tv = 1.0 if (i, j, k) in tgt else 0.0
                    e = abs(yv / float(S) - tv)
                    maxe = max(maxe, e); frob += e * e
        extra = f" [VERIFIED: L_inf={maxe:.4f}, Frob^2={frob:.4f}]"
    print(f"  m={m}, S={S}, |L|<={linf} (L_inf<={linf/S:.4f}) -> {st.upper():7s} ({el:.3f}s){extra}", flush=True)

for m, S in [(4, 4), (5, 4), (5, 5), (6, 4), (6, 5), (6, 6)]:
    test_ms(m, S, 1, 12)

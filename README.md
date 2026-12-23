# Polynomial-Time Multi-Output `LUT-6` Resynthesis via Care-Set Projection and Spectral Divisor Ranking
#### *Open Technical Note & Reproducible Artifact Release (Unrefereed)*

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25558609.svg)](https://doi.org/10.5281/zenodo.25558609)

**Author:** Chad Barb (Independent Researcher · `chadbarb@gmail.com`)  
**Zenodo DOI:** [`10.5281/zenodo.25558609`](https://doi.org/10.5281/zenodo.25558609)  
**Technical Note PDF:** [`paper/paper.pdf`](paper/paper.pdf) ([LaTeX source](paper/paper.tex))

> **Scope, Attribution & AI Collaboration Disclosure:**  
> This repository is shared as an **informal, unrefereed technical note and reproducible artifact release**—not as a formal peer-reviewed paper—published in the hope that its algebraic framework, polynomial-time resynthesis kernels, ablation findings, and formally verified circuit netlists prove useful to researchers and engineers in logic synthesis and algebraic complexity.  
> Following transparent open-science accountability norms (COPE / ACM / Zenodo), **Chad Barb** is the responsible human author who conceived the motivating hypothesis (asking whether OpenAI's late-2026 **Arithmetic Tensor Geometry (ATG)** preprints could be compiled into an executable tool to tighten operation bounds and augment EDA circuit synthesis), provided the compute hardware, and guided and curated the investigation—including auditing results against the live `112`-open-PR frontier (`PR #35–#151`), enforcing strict linear/polynomial complexity in network size $O(N_{\text{LUT}})$, and framing black-box netlist optimization as multi-output algebraic $K$-LUT resynthesis. **Both the standalone `ATGL` / `atgc.py` prototype compiler and the bulk of the subsequent algebraic derivations, native C/Python resynthesis engines, formal equivalence verifications (`Bitwuzla` / `Yosys` / Stock Berkeley `ABC`), and manuscript drafting were carried out by Gemini Carbon** (Google DeepMind, via Antigravity) under the author's guidance. Every mathematical claim and circuit netlist reported here is machine-verified, and all code is MIT-licensed for independent inspection.

---

## Overview & Three-Stage Progression (`O(N_LUT)` Complexity Guarantee)

1. **Stage I — Exploratory Origin Study: $2$-Adic Carry Lifting & Single-Stage Limits (`ATGL` / `atgc.py`):**
   - Explores finite-shot Two-Error decompositions $Y = S \cdot T + p^q G + L$ ($\|L\|_\infty \le \ell$) with `< 1 ms` Smith Normal Form ($\Phi_p$) and Farkas–Syzygy cut-capacity ($D_{\text{cut}}^*(r, |S|/\ell)$) static pruning, showing both where $2$-adic carry lifting helps (multiplicative-depth-1 4-bit cryptographic S-boxes over $\mathbb{Z}/8\mathbb{Z}$, $9 \to 7$ `INT4` `AES` $\mathbb{F}_{2^4}$ products, and `64` $2$-adic vs. `0` $\mathbb{F}_2$ window rewrites across `11 / 13` converged EPFL AIGs) and why single-stage border rank loses to multi-level Boolean DAG reuse at larger widths—motivating the pivot to Stages II–III (which drive 100% of our EPFL `LUT-6` leaderboard and `MtM` gains).
2. **Stage II — Black-Box `LUT-6` Resynthesis via Spectral Divisor Ranking & Bit-Parallel Resubstitution:**
   - $O(|E|)$ hypergraph Laplacian + 2nd-order `XOR`-aware spectral–functional wire coordinate embedding $\Phi$, 18-instruction bitwise Möbius `ANF` affine-`XOR` pin deflation, 1-cycle `0..4`-divisor differential-cover resubstitution, `+0`-LUT lateral fanout-unpinning (`fo: 2 -> 1`, strict monotone potential $\Phi_{\text{fo}} = \#\{w : \text{fo}(w) \le 1\}$), output-coupled sibling cascades, global cross-cone shared-encoder hashing ($2M \to M + 1$), and polarity-aware care-set `2 -> 1` node merging.
3. **Stage III — Upper-Triangular Chromatic Contraction, $O(N_{\text{LUT}})$ Streaming $2^{n_{\text{PI}}}$ Care Projection, & Multi-Output Box Rip-Up:**
   - **Master Upper-Triangular 64-Vertex Pure-Conflict Chromatic Contraction (`Theorem 4*`):** Unifies local rewrites across arbitrary helper budgets $b \in \{0..4\}$ ($\chi \le 2^b$), heterogeneous residual supports $B_{\pi(r)}$, and `< 3 µs` incremental chromatic Micro-CEGAR up to cut-width $W \le 32$ without $2^W$ truth tables.
   - **Lock-Free Multi-Threaded $O(N_{\text{LUT}})$ Streaming $2^{n_{\text{PI}}}$ Whole-Chip Engine (`n_pi <= 32`):** 128-bit commutative complement-invariant additive hashing + exact non-reconvergent top-down `MFFC` backward-`ODC` propagation & 6-support dictionary coalescing.
   - **Bounded-$K$ ($K \le 18$) Multi-Output Convex Box Rip-Up Resynthesis:** Erases internal DAG boundaries across multi-output convex boxes and resynthesizes top-down via joint chromatic quotient cascades under **monotonicity-filtered exact $2^{n_{\text{PI}}}$ streaming `SDC`** (`n_pi <= 32`) and **`1,048,576`-vector `SDC`-Box Micro-CEGAR** (`n_pi > 32`).

---

## Official EPFL `lsils/benchmarks` Results (Audited Through `PR #151`, `112` Open PRs)

Executed CPU-only on **an Apple M5 Max** (`~180` total CPU core-hours across all synthesis, streaming, and formal equivalence runs; `< 0.5` core-hours for Stage I proofs & AIG ablations; and **approximately \$24 in total AI model inference cost**) and certified with Stock Berkeley `ABC` (`read_blif; &get -m; &ps` and `cec -n`) and exhaustive $2^{24}/2^{32}$ truth-table verification. On `Size` tracks, `LUT-6` count is the primary metric; on `Depth` tracks, rankings are lexicographic in `(Level count, LUT-6 count)`, where `LUT-6` count is the official tie-breaker at minimum logic depth:

| # | Official EPFL Track | Published 2026 `master` | Best Open PR (`<= #151`) / Baseline | **This Release (Verified)** | Margin vs. `#1` Open PR |
| :---: | :--- | :---: | :---: | :---: | :---: |
| **A1** | **`div` (`Depth`, `45L` tie-break)** | `30,849 / 170L` | `16,141 / 45L` (`PR #125`) | **`15,910 / 45L`** | **`-231` LUT-6s (`#1` @ min `45L`)** |
| **A2** | **`sqrt` (`Depth`, `32L` tie-break)** | `45,934 / 150L` | `153,537 / 32L` (`PR #149`) | **`153,428 / 32L`** | **`-109` LUT-6s (`#1` @ min `32L`)** |
| **A3** | **`log2` (`Depth`, `16L` tie-break)** | `9,392 / 51L` | `10,769 / 16L` (`PR #136`) | **`10,724 / 16L`** | **`-45` LUT-6s (`#1` @ min `16L`)** |
| **A4** | **`multiplier` (`Depth`, `9L` tie-break)** | `6,381 / 25L` | `4,721 / 9L` (`PR #125`) | **`4,688 / 9L`** | **`-33` LUT-6s (`#1` @ min `9L`)** |
| **A5** | **`square` (`Depth`, `8L` tie-break)** | `3,690 / 10L` | `2,940 / 8L` (`PR #132`) | **`2,924 / 8L`** | **`-16` LUT-6s (`#1` @ min `8L`)** |
| **A6** | **`sin` (`Depth`, `8L` tie-break)** | `666,529 / 10L` | `557,988 / 8L` (`PR #147`) | **`557,977 / 8L`** | **`-11` LUT-6s (`#1` @ min `8L`, $2^{24}$ exact)** |
| **A7** | **`log2` (`Size`, primary)** | `5,986 / 300L` | `3,823 / 216L` (`PR #127`) | **`3,817 / 216L`** | **`-6` LUT-6s (Outright `#1` Size)** |
| **A8** | **`square` (`Size`, primary)** | `2,894 / 192L` | `1,794 / 97L` (`PR #151`) | **`1,790 / 97L`** | **`-4` vs `#151` / `-6` vs `#125` (`#1`)** |
| **A9** | **`multiplier` (`Size`, primary)** | `4,282 / 229L` | `3,057 / 111L` (`PR #151`; `#125`: `3,060`) | **`3,055 / 122L`** | **`-2` vs `#151` / `-5` vs `#125` (`#1`)** |
| **A10** | **`mem_ctrl` (`Depth`, `5L` tie-break)** | `1,716 / 5L` | `1,605 / 5L` (`PR #139`) | **`1,603 / 5L`** | **`-2` LUT-6s (`#1` @ min `5L`)** |
| **A11** | **`hyp` (`Size`, primary)** | `36,451 / 4,899L` | `21,751 / 8,210L` (`PR #151`; `#125`: `21,768`) | **`21,750 / 8,257L`** | **`-1` vs `#151` / `-18` vs `#125` (`#1`)** |
| **A12** | **`adder` (`Depth`, `4L` tie-break)** | `339 / 5L` | `432 / 4L` (`PR #134`) | **`431 / 4L`** | **`-1` LUT-6 (`#1` @ min `4L`)** |
| **A13** | **`sin` (`Size`, primary)** | `994 / 115L` | `571 / 87L` (`PR #123`) | **`570 / 87L`** | **`-1` LUT-6 (Outright `#1` Size)** |
| **A14** | **`mem_ctrl` (`Size`, primary)** | `1,669 / 27L` | `1,545 / 19L` (`PR #122`) | **`1,544 / 22L`** | **`-1` LUT-6 (Outright `#1` Size)** |
| **B1** | **`sin` (`Depth` Pareto @ `10L`)** | `666,529 / 10L` | `359,680 / 10L` (`PR #63`) | **`359,205 / 10L`** | **`-475` LUT-6s (`#1` @ `10L`, `cec` PASS)** |
| **B2** | **`sqrt` (`Depth` Pareto @ `47L`)** | `45,934 / 150L` | `30,400 / 47L` (`PR #125`) | **`30,094 / 47L`** | **`-306` LUT-6s (`#1` @ `47L`, `cec` PASS)** |
| **B3** | **`hyp` (`Depth` Pareto @ `85L`)** | `176,274 / 458L` | `63,467 / 85L` (`PR #125`) | **`63,350 / 85L`** | **`-117` LUT-6s (`#1` @ `85L`, `cec` PASS)** |

*(In addition, $K \le 16$ multi-output box rip-up reduces $59$-level `hyp` (`PR #150`, `284,801 / 59L`) to `284,465 / 59L` (`-336` LUT-6s), and on the `17.07M`-`LUT-6` EPFL `MtM` suite `sixteen`, `twenty`, `twentythree`, the exact same $O(N_{\text{LUT}})$ architecture eliminates **`-578,108` `LUT-6`s (`-3.39%`)**—`-82,790` on `sixteen`, `-219,051` on `twenty`, and `-276,267` on `twentythree`, all certified by Stock `ABC &get -m; &ps`—versus `-16` `LUT-6`s for Stock `ABC lutpack` and `3 / 3` timeouts for `ABC SAT mfs2`.)*

---

## Building & Running

All native C engines compile with any standard C11 compiler (`clang` or `gcc`), and verification uses open-source tools packaged in [OSS CAD Suite](https://github.com/YosysHQ/oss-cad-suite-build) (`bitwuzla`, `yosys`, and Stock Berkeley `ABC` / `yosys-abc`) with Python $\ge 3.9$:

```bash
make
./verify_frontier_netlists.sh
python3 src/blif_resynth_cli.py --in netlists/epfl_2027_frontier/log2_size_2027.blif --out /tmp/out.blif --mode size
```

## Repository Structure

```text
poly-lut6-resynth/
├── Makefile                               # Cross-platform macOS/Linux C11 build
├── paper/
│   ├── paper.tex                          # LaTeX technical note source
│   └── paper.pdf                          # Compiled technical note PDF
├── src/
│   ├── atgc.py                            # Stage I: ATGL finite-shot Two-Error & 2-adic DSL compiler
│   ├── atgc_ring_engine.c                 # Stage I: Native gauge-orbit clique prover
│   ├── farkas_syzygy_fast.c               # Stage I: Farkas-Syzygy Two-Error cut-capacity solver
│   ├── padic_aes_gf16_bench.c             # Stage I: 7-multiply INT4 AES GF(2^4) ARM64 NEON benchmark
│   ├── padic_border_rank_lab.py           # Stage I: 2-adic border-rank experiments (W-state, GF(2^3), GF(2^4))
│   ├── verify_breakthroughs.py            # Stage I: Depth-1 Z/8Z cryptographic S-box proofs & CMOS audits
│   ├── check_s_limit.py                   # Stage I: Minimax l_infinity 2x2 matrix multiplication SMT proofs
│   ├── atg_epfl_rewriter.py               # Stage I: Multi-output binary-AIGER 2-adic rewriter & F_2 ablation
│   ├── spectral_resub_merge_engine.c      # Stage II: Spectral layout embedding, 0..4-div resub, care merging
│   ├── chromatic_unified_engine.c         # Stage III: Theorem 4* 64-vertex DSATUR chromatic contraction & ANF
│   ├── fullchip_odc_engine.c              # Stage III: Exhaustive 2^{24} & full-TFO ODC resub/merge kernel
│   ├── stream_exhaustive_engine.c         # Stage III: Lock-free O(N_LUT) streaming 2^{n_PI} hash/MFFC-ODC/SDC
│   ├── region_resynth_engine.c            # Stage III: K <= 18 multi-output convex box rip-up resynthesizer
│   └── blif_resynth_cli.py                # Standalone CLI driver for LUT-6 BLIF algebraic resynthesis
├── netlists/
│   └── epfl_2027_frontier/                # Verified LUT-6 BLIF netlists
├── verify_frontier_netlists.sh
├── EPFL_2027_PR_BODY.md
├── CITATION.cff
├── .zenodo.json
└── LICENSE
```

## Acknowledgments & Open-PR Credit

We credit OpenAI's 2026 preprints on *Euclidean Geometry in the Asymptotic Spectrum of Tensors* and *Arithmetic Tensor Geometry* ([`openai/math`](https://github.com/openai/math)) as the theoretical inspiration behind `ATGL` / `atgc.py`. Our resynthesized `LUT-6` netlists build directly upon open IWLS 2027 pull requests to [`lsils/benchmarks`](https://github.com/lsils/benchmarks/pulls): we credit `PR #63` (W.-T. Chen), `PR #122`, `PR #123`, `PR #127`, `PR #134`, `PR #136`, `PR #139`, and `PR #140` (`@jareth89-gif` / Anthony Flowers), `PR #125` (`@ChenYin31` / Astra 6.3), `PR #126` & `PR #148` (A. Perebikovsky / Kvanta), `PR #130` & `PR #132` (`@cezar-trisca` / Partcl), `PR #147` (B. Kim & Y. Wang), `PR #149` & `PR #150` (J. Tripodo), and `PR #151` (Z. Hu), and acknowledge concurrent open `PR #42` (K. Alexander / Proving Ground EDA) and `PR #46` (`lmtlssss`).

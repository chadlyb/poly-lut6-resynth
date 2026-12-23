# Pull Request Description for `lsils/benchmarks` (IWLS 2027 `LUT-6` `Size` & `Depth` Tables)

> **Title:** `Submit 14 #1 LUT-6 entries (6 size, 8 depth): div/D 15910/45, sqrt/D 153428/32, log2/D 10724/16, mult/D 4688/9, sq/D 2924/8, sin/D 557977/8, mem_ctrl/D 1603/5, adder/D 431/4, log2/S 3817/216, sq/S 1790/97, mult/S 3055/122, hyp/S 21750/8257, sin/S 570/87, mem_ctrl/S 1544/22`

---

## Summary
- **Author:** Chad Barb (`chadbarb@gmail.com`), Independent Researcher
- **Technical Note & Open-Source Code:** [`https://github.com/chadlyb/poly-lut6-resynth`](https://github.com/chadlyb/poly-lut6-resynth) · **Zenodo DOI:** [`10.5281/zenodo.25558609`](https://doi.org/10.5281/zenodo.25558609)
- **AI Contribution Disclosure:** Guided and curated by the author, with polynomial-time algebraic resynthesis kernels, $O(N_{\text{LUT}})$ streaming $2^{n_{\text{PI}}}$ engines, formal equivalence verification, and accompanying technical note developed primarily by **Gemini Carbon** (Google DeepMind, via Antigravity). Shared openly in hopes the netlists and methods prove useful to the community.
- **Compute & Cost:** `~180` CPU core-hours total across the entire multi-track exploration, $2^{24}/2^{32}$ streaming, and formal equivalence campaign on **an Apple M5 Max** (CPU-only, zero GPU), and **approximately `$24` in total AI model inference cost**.
- **Scope:** **14 `#1` `LUT-6` netlists** (`6` **size-table** entries strictly lowering primary `LUT-6` count in `best_results/size/*_size_2027.blif`, and `8` **depth-table** entries matching the minimum known logic depth and winning the `LUT-6` area tie-breaker in `best_results/depth/*_depth_2027.blif`), audited against both the published August 2026 `master` table (`82d8cc6`) and all `112` open pull requests (`PR #35–#151`, audited December 23, 2026 UTC):

### Size Table (`6` Entries — Primary `LUT-6` Metric)

| Benchmark (`Size`) | Published 2026 (`82d8cc6`) | Prior Best Open PR (`<= #151`) | **This PR (`LUT-6` / `Lev`)** | Delta vs. Prior `#1` Open PR |
| :--- | :---: | :---: | :---: | :---: |
| `log2` | `5,986 / 300` | `3,823 / 216` (`PR #127`) | **`3,817 / 216`** | **`-6` LUT-6** |
| `square` | `2,894 / 192` | `1,794 / 97` (`PR #151`; `PR #125`: `1,796 / 97`) | **`1,790 / 97`** | **`-4` LUT-6 vs `#151`** (`-6` vs `#125`) |
| `multiplier` | `4,282 / 229` | `3,057 / 111` (`PR #151`; `PR #125`: `3,060 / 111`) | **`3,055 / 122`** | **`-2` LUT-6 vs `#151`** (`-5` vs `#125`) |
| `hyp` | `36,451 / 4,899` | `21,751 / 8,210` (`PR #151`; `PR #125`: `21,768 / 8,257`) | **`21,750 / 8,257`** | **`-1` LUT-6 vs `#151`** (`-18` vs `#125`) |
| `sin` | `994 / 115` | `571 / 87` (`PR #123`) | **`570 / 87`** | **`-1` LUT-6** |
| `mem_ctrl` | `1,669 / 27` | `1,545 / 19` (`PR #122`) | **`1,544 / 22`** | **`-1` LUT-6** |

### Depth Table (`8` Entries — Minimum Depth Maintained, `LUT-6` Tie-Breaker Improved)

| Benchmark (`Depth`) | Published 2026 (`82d8cc6`) | Prior Best Open PR (`<= #151`) | **This PR (`LUT-6` / `Lev`)** | Delta vs. Prior `#1` Open PR |
| :--- | :---: | :---: | :---: | :---: |
| `div` | `30,849 / 170` | `16,141 / 45` (`PR #125`) | **`15,910 / 45`** | **`-231` LUT-6** (same `45L` min depth) |
| `sqrt` | `45,934 / 150` | `153,537 / 32` (`PR #149`) | **`153,428 / 32`** | **`-109` LUT-6** (same `32L` min depth) |
| `log2` | `9,392 / 51` | `10,769 / 16` (`PR #136`) | **`10,724 / 16`** | **`-45` LUT-6** (same `16L` min depth) |
| `multiplier` | `6,381 / 25` | `4,721 / 9` (`PR #125`) | **`4,688 / 9`** | **`-33` LUT-6** (same `9L` min depth) |
| `square` | `3,690 / 10` | `2,940 / 8` (`PR #132`) | **`2,924 / 8`** | **`-16` LUT-6** (same `8L` min depth) |
| `sin` | `666,529 / 10` | `557,988 / 8` (`PR #147`) | **`557,977 / 8`** | **`-11` LUT-6** (same `8L` min depth) |
| `mem_ctrl` | `1,716 / 5` | `1,605 / 5` (`PR #139`) | **`1,603 / 5`** | **`-2` LUT-6** (same `5L` min depth) |
| `adder` | `339 / 5` | `432 / 4` (`PR #134`) | **`431 / 4`** | **`-1` LUT-6** (same `4L` min depth) |

## Method
Starting from the credited open-PR netlists, we apply a polynomial/linear-in-network-size ($O(N_{\text{LUT}})$) algebraic `LUT-6` resynthesis framework:
1. **Master Upper-Triangular 64-Vertex Pure-Conflict Chromatic Contraction ($\chi \le 2^b, W \le 32$):** Projects chip `SDC + ODC` care vectors onto 64-vertex pure-conflict graphs solved via bitmask DSATUR for helper budgets $b \in \{0..4\}$, heterogeneous per-output residual supports, sibling output-as-encoder cascades, 18-instruction bitwise Möbius `ANF` affine-`XOR` deflation, and polarity-aware care-manifold `2 -> 1` merging.
2. **Bit-Parallel Differential Multi-Divisor Resubstitution & `+0`-LUT Lateral Fanout Unpinning:** Screens `0..4`-divisor tuples in 1 CPU cycle over care-conflict witness pairs (including exhaustive $2^{24}$ `87`-level full-chip-`ODC` feeder elimination on `sin` size) and escapes `|MFFC| == 1` plateaus via monotone-potential `fo: 2 -> 1` unpinning.
3. **Bounded-$K$ ($K \le 18$) Multi-Output Convex Box Rip-Up Resynthesis & Monotonicity-Filtered Exact $2^{32}$ Streaming `SDC`:** Carves convex multi-output boxes, erases internal LUTs, and resynthesizes top-down via joint chromatic quotient cascades—using `65k`-vector monotonicity pruning + a single multi-threaded $O(N_{\text{LUT}})$ $2^{32}$ forward streaming pass to extract 100%-exact `SDC` masks on `log2` size (`3,823 -> 3,818 -> 3,817`) and `1M`-vector `SDC`-Box Micro-CEGAR on `square` size (`1,794 -> 1,790`).

- **Method name (for the participants table):** `Polynomial-time chromatic quotient & streaming multi-box LUT-6 resynthesis`
- **Method description (for the participants table):** `Upper-triangular 64-vertex chromatic contraction, bit-parallel differential resubstitution, and O(N) streaming 2^n SDC/ODC multi-output box rip-up; code and technical note at https://github.com/chadlyb/poly-lut6-resynth (DOI: 10.5281/zenodo.25558609)`

## Credit & Provenance
Almost all of the architectural and low-depth topological design of these circuits belongs to the upstream open-PR authors:
- `div` (`depth`), `multiplier` (`depth` & `size`), `hyp` (`size`): Built directly on **PR #125** (`@ChenYin31`, Astra 6.3, Dec 17 revision; compared also against **PR #151** by Z. Hu on `multiplier` and `hyp` size).
- `sqrt` (`depth`): Built directly on **PR #149** (`@jjtripodo-lgtm`, John Tripodo).
- `sin` (`depth`): Built directly on **PR #147** (`@byungkim113`, Byung Kim & Yucheng Wang), which refined **PR #140** (`@jareth89-gif`, Anthony Flowers) and **PR #125** (`@ChenYin31`).
- `square` (`size`): Built directly on **PR #151** (`@HuZhang0`, Zhang Hu), which refined **PR #125** (`@ChenYin31`).
- `square` (`depth`): Built directly on **PR #132** (`@cezar-trisca`, Partcl), refining **PR #125**.
- `log2` (`depth`): Built directly on **PR #136** (`@jareth89-gif`, Anthony Flowers), refining **PR #125** and **PR #130** (`@cezar-trisca`).
- `log2` (`size`): Built directly on **PR #127** (`@jareth89-gif`), refining **PR #128** (`@michielkosters` / A. Perebikovsky, Kvanta) and **PR #125**.
- `sin` (`size`): Built directly on **PR #123** (`@jareth89-gif`), refining **PR #125** and **PR #126** (`@michielkosters`).
- `mem_ctrl` (`size`): Built directly on **PR #122** (`@jareth89-gif`), refining **PR #125** and **PR #126**.
- `mem_ctrl` (`depth`): Built directly on **PR #139** (`@jareth89-gif`), refining **PR #125** and **PR #126**.
- `adder` (`depth`): Built directly on **PR #134** (`@jareth89-gif`), refining **PR #125** and **PR #63** (`@WentseChen`).

## Verification
All 14 files are pure combinational `.blif` netlists (`maxfi <= 6`, canonical PI/PO counts and positional port order) verified structurally with unmodified Stock Berkeley `ABC` (`abc -c "read_blif <file>; &get -m; &ps"`; note `div_depth_2027.blif` has `15,910` `.names` nodes in `print_stats` and `15,909` `K=6` LUTs under `&get -m; &ps` at `45` levels):
- **13 / 14 entries** (`div/D`, `sqrt/D`, `log2/D`, `multiplier/D`, `square/D`, `mem_ctrl/D`, `adder/D`, `log2/S`, `square/S`, `multiplier/S`, `hyp/S`, `sin/S`, `mem_ctrl/S`) pass unmodified Stock Berkeley `ABC` combinational equivalence checking directly against their credited parent netlist (`abc -c "cec -n <parent_blif> <submitted_blif>"` -> `Networks are equivalent`; `sin/S` and `log2/S` were additionally verified across all $2^{24}$ and $2^{32}$ primary inputs).
- **`sin` (`depth`, `557,977 / 8`):** Each multi-output box rewrite is bit-exact across all $2^K$ cut assignments, and the full 25-output netlist was verified exhaustively across **all $2^{24} = 16,777,216$ input patterns** (`419,430,400` output-bit comparisons, zero mismatches) against `PR #147`.

## Files (`14` Added Netlists)
- `best_results/size/hyp_size_2027.blif`
- `best_results/size/log2_size_2027.blif`
- `best_results/size/mem_ctrl_size_2027.blif`
- `best_results/size/multiplier_size_2027.blif`
- `best_results/size/sin_size_2027.blif`
- `best_results/size/square_size_2027.blif`
- `best_results/depth/adder_depth_2027.blif`
- `best_results/depth/div_depth_2027.blif`
- `best_results/depth/log2_depth_2027.blif`
- `best_results/depth/mem_ctrl_depth_2027.blif`
- `best_results/depth/multiplier_depth_2027.blif`
- `best_results/depth/sin_depth_2027.blif`
- `best_results/depth/sqrt_depth_2027.blif`
- `best_results/depth/square_depth_2027.blif`

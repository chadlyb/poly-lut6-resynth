/*
 * region_resynth_engine.c
 * Stage III Native C Kernel: Polynomial-Time Multi-Output Convex Box Rip-Up
 * Resynthesizer (F: F_2^K -> {0,1,*}^M, K <= 18), Bit-Parallel Active-Bucket
 * 64x64 Chromatic Conflict Construction, 1-Swap Bound-Set Search, Fiber-Cofactor
 * 1-LUT Closure, and 1,048,576-Vector Structured+Random Chip Simulation.
 * Released under the MIT License.
 */

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define MAX_K_BOX     18
#define MAX_PTS_BOX   262144 /* 2^18 */
#define MAX_NW_BOX    4096   /* 262144 / 64 */
#define MAX_B_COLS    4096   /* 2^12 cofactor columns (`nb <= 12`) */
#define MAX_POOL_SIG  128
#define MAX_BOX_OUTS  64

static void eval_lut6_box(
    int k,
    const uint64_t * const in_ptrs[6],
    uint64_t tt,
    int nw,
    uint64_t valid_w0,
    uint64_t *dst
) {
    if (k == 0) {
        uint64_t v = (tt & 1ULL) ? ~0ULL : 0ULL;
        for (int w = 0; w < nw; w++) dst[w] = v;
        dst[0] &= valid_w0;
        return;
    }
    if (k == 1) {
        uint64_t b0 = (tt & 1ULL) ? ~0ULL : 0ULL;
        uint64_t b1 = ((tt >> 1) & 1ULL) ? ~0ULL : 0ULL;
        const uint64_t *p0 = in_ptrs[0];
        for (int w = 0; w < nw; w++) {
            uint64_t x0 = p0[w];
            dst[w] = (b0 & (~x0)) | (b1 & x0);
        }
        dst[0] &= valid_w0;
        return;
    }
    if (k == 2) {
        uint64_t m0 = (tt & 1ULL) ? ~0ULL : 0ULL;
        uint64_t m1 = ((tt >> 1) & 1ULL) ? ~0ULL : 0ULL;
        uint64_t m2 = ((tt >> 2) & 1ULL) ? ~0ULL : 0ULL;
        uint64_t m3 = ((tt >> 3) & 1ULL) ? ~0ULL : 0ULL;
        const uint64_t *p0 = in_ptrs[0], *p1 = in_ptrs[1];
        for (int w = 0; w < nw; w++) {
            uint64_t x0 = p0[w], nx0 = ~x0;
            uint64_t x1 = p1[w], nx1 = ~x1;
            dst[w] = (((m0 & nx0) | (m1 & x0)) & nx1) | (((m2 & nx0) | (m3 & x0)) & x1);
        }
        dst[0] &= valid_w0;
        return;
    }
    if (k == 3) {
        uint8_t b0 = (uint8_t)(tt & 0xFFU);
        const uint64_t *p0 = in_ptrs[0], *p1 = in_ptrs[1], *p2 = in_ptrs[2];
        for (int w = 0; w < nw; w++) {
            uint64_t x0 = p0[w], n0 = ~x0;
            uint64_t x1 = p1[w], n1 = ~x1;
            uint64_t x2 = p2[w], n2 = ~x2;
            uint64_t q00 = n0 & n1, q01 = x0 & n1, q10 = n0 & x1, q11 = x0 & x1;
            uint64_t lo[8] = {
                q00 & n2, q01 & n2, q10 & n2, q11 & n2,
                q00 & x2, q01 & x2, q10 & x2, q11 & x2
            };
            uint64_t acc = 0ULL;
            uint8_t t = b0;
            while (t) {
                int b = __builtin_ctz((unsigned int)t);
                acc |= lo[b];
                t &= (uint8_t)(t - 1U);
            }
            dst[w] = acc;
        }
        dst[0] &= valid_w0;
        return;
    }

    int n_hi = 1 << (k - 3);
    const uint64_t *p0 = in_ptrs[0], *p1 = in_ptrs[1], *p2 = in_ptrs[2], *p3 = in_ptrs[3];
    const uint64_t *p4 = (k >= 5) ? in_ptrs[4] : NULL;
    const uint64_t *p5 = (k == 6) ? in_ptrs[5] : NULL;

    for (int w = 0; w < nw; w++) {
        uint64_t x0 = p0[w], n0 = ~x0;
        uint64_t x1 = p1[w], n1 = ~x1;
        uint64_t x2 = p2[w], n2 = ~x2;
        uint64_t q00 = n0 & n1, q01 = x0 & n1, q10 = n0 & x1, q11 = x0 & x1;
        uint64_t lo[8] = {
            q00 & n2, q01 & n2, q10 & n2, q11 & n2,
            q00 & x2, q01 & x2, q10 & x2, q11 & x2
        };
        uint64_t hi[8];
        uint64_t x3 = p3[w], n3 = ~x3;
        if (k == 4) {
            hi[0] = n3; hi[1] = x3;
        } else if (k == 5) {
            uint64_t x4 = p4[w], n4 = ~x4;
            hi[0] = n3 & n4; hi[1] = x3 & n4; hi[2] = n3 & x4; hi[3] = x3 & x4;
        } else {
            uint64_t x4 = p4[w], n4 = ~x4;
            uint64_t x5 = p5[w], n5 = ~x5;
            uint64_t h00 = n3 & n4, h01 = x3 & n4, h10 = n3 & x4, h11 = x3 & x4;
            hi[0] = h00 & n5; hi[1] = h01 & n5; hi[2] = h10 & n5; hi[3] = h11 & n5;
            hi[4] = h00 & x5; hi[5] = h01 & x5; hi[6] = h10 & x5; hi[7] = h11 & x5;
        }
        uint64_t res = 0ULL;
        for (int h = 0; h < n_hi; h++) {
            uint8_t bh = (uint8_t)((tt >> (8 * h)) & 0xFFU);
            if (!bh) continue;
            if (bh == 0xFFU) { res |= hi[h]; continue; }
            uint64_t acc = 0ULL;
            while (bh) {
                int b = __builtin_ctz((unsigned int)bh);
                acc |= lo[b];
                bh &= (uint8_t)(bh - 1U);
            }
            res |= (acc & hi[h]);
        }
        dst[w] = res;
    }
    dst[0] &= valid_w0;
}

static void init_basis_waveforms(int K, int nw, uint64_t valid_w0, uint64_t *sim) {
    static const uint64_t base6[6] = {
        0xAAAAAAAAAAAAAAAAULL,
        0xCCCCCCCCCCCCCCCCULL,
        0xF0F0F0F0F0F0F0F0ULL,
        0xFF00FF00FF00FF00ULL,
        0xFFFF0000FFFF0000ULL,
        0xFFFFFFFF00000000ULL
    };
    for (int j = 0; j < K; j++) {
        uint64_t *dst = sim + (size_t)j * nw;
        if (j < 6) {
            uint64_t p = base6[j] & valid_w0;
            for (int w = 0; w < nw; w++) dst[w] = p;
        } else {
            int bp = j - 6;
            for (int w = 0; w < nw; w++) {
                dst[w] = (((w >> bp) & 1) != 0) ? ~0ULL : 0ULL;
            }
        }
    }
}

/* ============================================================================
 * 1. EXACT BOX TRUTH-TABLE EVALUATOR (`2^K` CUT ASSIGNMENTS)
 * ============================================================================ */
int atg_eval_box_truth_tables(
    int K,                          /* 1 .. 14 */
    int n_int,                      /* internal LUT count */
    const int *fanin_cnt,           /* [n_int] */
    const int *fanins,              /* [n_int * 6], local IDs in `0 .. K + n_int - 1` */
    const uint64_t *lut_tt,         /* [n_int] */
    int M,                          /* box outputs */
    const int *out_local_ids,       /* [M] */
    uint64_t *out_tts               /* [M * nw_box] */
) {
    if (K < 1 || K > MAX_K_BOX || n_int < 0 || M < 1) return 0;
    int nw = (K <= 6) ? 1 : (1 << (K - 6));
    uint64_t valid_w0 = (K < 6) ? ((1ULL << (1 << K)) - 1ULL) : ~0ULL;
    int tot = K + n_int;

    uint64_t *sim = (uint64_t *)malloc((size_t)tot * nw * sizeof(uint64_t));
    if (!sim) return 0;

    init_basis_waveforms(K, nw, valid_w0, sim);

    for (int ni = 0; ni < n_int; ni++) {
        int k = fanin_cnt[ni];
        const uint64_t *ip[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
        for (int j = 0; j < k; j++) {
            ip[j] = sim + (size_t)fanins[ni * 6 + j] * nw;
        }
        eval_lut6_box(k, ip, lut_tt[ni], nw, valid_w0, sim + (size_t)(K + ni) * nw);
    }

    for (int m = 0; m < M; m++) {
        memcpy(
            out_tts + (size_t)m * nw,
            sim + (size_t)out_local_ids[m] * nw,
            (size_t)nw * sizeof(uint64_t)
        );
    }
    free(sim);
    return nw;
}

/* ============================================================================
 * 2. PROJECT CHIP `SDC` VECTORS ONTO `2^K` CUT SPACE (`K <= 14`)
 * ============================================================================ */
int atg_project_chip_sdc_onto_cut(
    int K,
    const int *cut_cids,            /* [K] */
    int n_sim_words,
    uint64_t valid_sim_w0,
    const uint64_t *chip_sim,       /* [N_chip * n_sim_words] */
    uint64_t *out_sdc_mask          /* [nw_box] */
) {
    if (K < 1 || K > MAX_K_BOX || n_sim_words <= 0) return 0;
    int nw_box = (K <= 6) ? 1 : (1 << (K - 6));
    uint64_t full_w0 = (K < 6) ? ((1ULL << (1 << K)) - 1ULL) : ~0ULL;

    memset(out_sdc_mask, 0, (size_t)nw_box * sizeof(uint64_t));
    const uint64_t *ptrs[MAX_K_BOX];
    for (int j = 0; j < K; j++) {
        ptrs[j] = chip_sim + (size_t)cut_cids[j] * n_sim_words;
    }

    int k_lo = (K <= 6) ? K : 6;
    int n_sat = 0;
    /* Odd stride coprime to `2^m` samples uniformly across all high & low PIs when `n_sim_words > 32768` */
    int w_stride = (n_sim_words > 32768) ? ((n_sim_words >> 13) | 1) : 1;

    for (int w = 0; w < n_sim_words; w += w_stride) {
        uint64_t valid = (w == 0) ? valid_sim_w0 : ~0ULL;
        if (!valid) continue;

        /* Partition 64 lanes across high `K - 6` bits into `<= 64` active buckets */
        int act_b[64];
        uint64_t act_m[64];
        act_b[0] = 0;
        act_m[0] = valid;
        int n_act = 1;

        for (int j = 6; j < K; j++) {
            uint64_t xj = ptrs[j][w];
            uint64_t nxj = ~xj;
            int bit_b = 1 << (j - 6);
            int next_n = 0;
            int next_b[64];
            uint64_t next_m[64];
            for (int a = 0; a < n_act; a++) {
                uint64_t m0 = act_m[a] & nxj;
                uint64_t m1 = act_m[a] & xj;
                if (m0) { next_b[next_n] = act_b[a]; next_m[next_n] = m0; next_n++; }
                if (m1) { next_b[next_n] = act_b[a] | bit_b; next_m[next_n] = m1; next_n++; }
            }
            memcpy(act_b, next_b, (size_t)next_n * sizeof(int));
            memcpy(act_m, next_m, (size_t)next_n * sizeof(uint64_t));
            n_act = next_n;
        }

        uint64_t xlo[6] = {0, 0, 0, 0, 0, 0};
        for (int j = 0; j < k_lo; j++) xlo[j] = ptrs[j][w];

        for (int a = 0; a < n_act; a++) {
            int b = act_b[a];
            uint64_t target_full = (b == 0) ? full_w0 : ~0ULL;
            if (out_sdc_mask[b] == target_full) continue;

            uint64_t cur[64];
            cur[0] = act_m[a];
            for (int j = 0; j < k_lo; j++) {
                uint64_t x = xlo[j], nx = ~x;
                int half = 1 << j;
                for (int c = half - 1; c >= 0; c--) {
                    uint64_t v = cur[c];
                    cur[c + half] = v & x;
                    cur[c] = v & nx;
                }
            }
            uint64_t prev = out_sdc_mask[b];
            uint64_t acc = prev;
            int n_lo = 1 << k_lo;
            for (int c = 0; c < n_lo; c++) {
                if (cur[c]) acc |= (1ULL << c);
            }
            out_sdc_mask[b] = acc;
            if (prev != target_full && acc == target_full) {
                n_sat++;
                if (n_sat == nw_box) return nw_box;
            }
        }
    }
    return nw_box;
}

/* ============================================================================
 * 3. POLYNOMIAL-TIME MULTI-OUTPUT BOX RIP-UP RESYNTHESIZER
 * ============================================================================ */

/* Flip bit `j` (`0 <= j < K`) of a `2^K` truth-table array (`nw` words) */
static void flip_cut_var_words(int j, int nw, const uint64_t *src, uint64_t *dst) {
    static const uint64_t lo_m[6] = {
        0x5555555555555555ULL,
        0x3333333333333333ULL,
        0x0F0F0F0F0F0F0F0FULL,
        0x00FF00FF00FF00FFULL,
        0x0000FFFF0000FFFFULL,
        0x00000000FFFFFFFFULL
    };
    if (j < 6) {
        int sh = 1 << j;
        uint64_t lm = lo_m[j];
        for (int w = 0; w < nw; w++) {
            uint64_t v = src[w];
            dst[w] = ((v & lm) << sh) | ((v >> sh) & lm);
        }
    } else {
        int wb = 1 << (j - 6);
        for (int w = 0; w < nw; w++) {
            dst[w] = src[w ^ wb];
        }
    }
}

/*
 * Check if output `(on_m, off_m)` (`nw` words over `2^K`) is realizable in ONE `LUT-6`
 * given `r` (`0 <= r <= 3`) fixed derived signals `e_ids[0..r-1]` plus `<= 6 - r` cut
 * inputs from `{0 .. K-1}` satisfying arrival budget `req_m`!
 * If yes, writes `(out_k, out_ins[6], out_tt)` and returns `1`.
 */
static int try_fiber_cofactor_1lut(
    int K,
    int nw,
    const uint64_t *pool_W,         /* [MAX_POOL_SIG * nw] */
    const int *sig_arr,             /* [MAX_POOL_SIG] */
    int is_size,
    int req_m,
    const uint64_t *on_m,
    const uint64_t *off_m,
    int r,                          /* 0 .. 3 derived signals */
    const int *e_ids,               /* [r] */
    const int *var_try_order,       /* [K] permutation of `0..K-1` (illegal arrival first!) */
    int *out_k,
    int *out_ins,                   /* [6] */
    uint64_t *out_tt
) {
    if (r < 0 || r > 3) return 0;
    for (int i = 0; i < r; i++) {
        if (!is_size && sig_arr[e_ids[i]] + 1 > req_m) return 0;
    }

    int n_fib = 1 << r;
    uint64_t *heap_buf = (uint64_t *)malloc((size_t)(2 * n_fib + 2) * nw * sizeof(uint64_t));
    if (!heap_buf) return 0;
    uint64_t *fib_on  = heap_buf;
    uint64_t *fib_off = heap_buf + (size_t)n_fib * nw;
    uint64_t *tmp_on  = fib_off + (size_t)n_fib * nw;
    uint64_t *tmp_off = tmp_on + nw;

    for (int f = 0; f < n_fib; f++) {
        uint64_t *fon = fib_on + (size_t)f * nw;
        uint64_t *foff = fib_off + (size_t)f * nw;
        for (int w = 0; w < nw; w++) {
            uint64_t mask = ~0ULL;
            for (int i = 0; i < r; i++) {
                uint64_t ew = pool_W[(size_t)e_ids[i] * nw + w];
                mask &= ((f >> i) & 1) ? ew : (~ew);
            }
            fon[w]  = on_m[w] & mask;
            foff[w] = off_m[w] & mask;
        }
    }

    int kept_mask = (1 << K) - 1;
    int n_kept = K;

    for (int idx = 0; idx < K; idx++) {
        int j = var_try_order[idx];
        int must_drop = (!is_size && sig_arr[j] + 1 > req_m) ? 1 : 0;

        int conflict = 0;
        for (int f = 0; f < n_fib && !conflict; f++) {
            const uint64_t *fon = fib_on + (size_t)f * nw;
            const uint64_t *foff = fib_off + (size_t)f * nw;
            flip_cut_var_words(j, nw, fon, tmp_on);
            for (int w = 0; w < nw; w++) {
                if (tmp_on[w] & foff[w]) {
                    conflict = 1;
                    break;
                }
            }
        }
        if (conflict) {
            if (must_drop) { free(heap_buf); return 0; }
            continue;
        }

        /* Drop variable `j` and fold both cofactors across all `2^r` fibers! */
        for (int f = 0; f < n_fib; f++) {
            uint64_t *fon = fib_on + (size_t)f * nw;
            uint64_t *foff = fib_off + (size_t)f * nw;
            flip_cut_var_words(j, nw, fon, tmp_on);
            flip_cut_var_words(j, nw, foff, tmp_off);
            for (int w = 0; w < nw; w++) {
                fon[w]  |= tmp_on[w];
                foff[w] |= tmp_off[w];
            }
        }
        kept_mask &= ~(1 << j);
        n_kept--;
    }

    free(heap_buf);
    if (r + n_kept > 6) return 0;

    /* Assemble final fanin list `(e_0 .. e_{r-1}, kept cut vars)` and extract 64-bit TT! */
    int k_tot = 0;
    for (int i = 0; i < r; i++) out_ins[k_tot++] = e_ids[i];
    for (int j = 0; j < K; j++) {
        if ((kept_mask >> j) & 1) out_ins[k_tot++] = j;
    }

    /* Project `(on_m, off_m)` onto `out_ins[0..k_tot-1]` */
    uint64_t s0 = 0ULL, s1 = 0ULL;
    const uint64_t *ip[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
    for (int p = 0; p < k_tot; p++) ip[p] = pool_W + (size_t)out_ins[p] * nw;

    for (int w = 0; w < nw; w++) {
        uint64_t c0 = off_m[w], c1 = on_m[w];
        if (!(c0 | c1)) continue;
        uint64_t cur0[64], cur1[64];
        cur0[0] = c0; cur1[0] = c1;
        for (int p = 0; p < k_tot; p++) {
            uint64_t x = ip[p][w], nx = ~x;
            int half = 1 << p;
            for (int c = half - 1; c >= 0; c--) {
                uint64_t v0 = cur0[c], v1 = cur1[c];
                cur0[c + half] = v0 & x; cur0[c] = v0 & nx;
                cur1[c + half] = v1 & x; cur1[c] = v1 & nx;
            }
        }
        int n_cells = 1 << k_tot;
        for (int c = 0; c < n_cells; c++) {
            if (cur0[c]) s0 |= (1ULL << c);
            if (cur1[c]) s1 |= (1ULL << c);
        }
    }
    if (s0 & s1) return 0;

    *out_k = k_tot;
    *out_tt = s1;
    return 1;
}

/* 64-vertex bitmask bipartite 2-coloring (`chi <= 2`). Returns 1 if bipartite, writing `out_tt` (`color 1` mask). */
static int two_color_64(const uint64_t adj[64], uint64_t *out_tt) {
    uint64_t visited = 0ULL;
    uint64_t col1 = 0ULL;
    for (int s = 0; s < 64; s++) {
        uint64_t sb = 1ULL << s;
        if (visited & sb) continue;
        if (adj[s] & sb) return 0;
        visited |= sb;
        if (adj[s] == 0ULL) continue;
        int q[64];
        int qh = 0, qt = 0;
        q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            int cu = (int)((col1 >> u) & 1ULL);
            uint64_t nbrs = adj[u];
            if (cu == 0) {
                if (nbrs & (visited & (~col1))) return 0;
            } else {
                if (nbrs & (visited & col1)) return 0;
            }
            uint64_t unvis = nbrs & (~visited);
            while (unvis) {
                int v = __builtin_ctzll(unvis);
                uint64_t vb = 1ULL << v;
                visited |= vb;
                if (cu == 0) col1 |= vb;
                q[qt++] = v;
                unvis &= unvis - 1ULL;
            }
        }
    }
    *out_tt = col1;
    return 1;
}

/* Greedy DSATUR 4-coloring (`chi <= 4`). Returns 1 if `<= 4`-colorable, writing `(e1_tt, e2_tt)`. */
static int four_color_dsatur_64(const uint64_t adj[64], uint64_t *out_e1, uint64_t *out_e2) {
    int color[64];
    uint8_t sat_mask[64];
    int deg[64];
    for (int i = 0; i < 64; i++) {
        if (adj[i] & (1ULL << i)) return 0;
        color[i] = -1;
        sat_mask[i] = 0U;
        deg[i] = __builtin_popcountll(adj[i]);
    }
    for (int step = 0; step < 64; step++) {
        int best_u = -1, best_sat = -1, best_deg = -1;
        for (int i = 0; i < 64; i++) {
            if (color[i] >= 0) continue;
            int sc = __builtin_popcount((unsigned int)sat_mask[i]);
            if (sc > best_sat || (sc == best_sat && deg[i] > best_deg)) {
                best_sat = sc; best_deg = deg[i]; best_u = i;
            }
        }
        if (best_u < 0) break;
        int chosen_c = -1;
        for (int c = 0; c < 4; c++) {
            if (!((sat_mask[best_u] >> c) & 1U)) { chosen_c = c; break; }
        }
        if (chosen_c < 0) return 0;
        color[best_u] = chosen_c;
        uint64_t nb = adj[best_u];
        while (nb) {
            int v = __builtin_ctzll(nb);
            sat_mask[v] |= (uint8_t)(1U << chosen_c);
            nb &= nb - 1ULL;
        }
    }
    uint64_t e1 = 0ULL, e2 = 0ULL;
    for (int i = 0; i < 64; i++) {
        int c = (color[i] >= 0) ? color[i] : 0;
        if (c & 1) e1 |= (1ULL << i);
        if (c & 2) e2 |= (1ULL << i);
    }
    *out_e1 = e1;
    *out_e2 = e2;
    return 1;
}

/*
 * Build `64 x 64` communication conflict graph `adj[0..63]` for output `m` over
 * `A` (`na <= 6` signals) conditioned on `B` (`nb <= 8` signals).
 * Returns 1 if `y_m` is well-defined on `A U B` (no internal `(alpha, beta)` collision), else 0.
 */
static int build_conflict_graph_64(
    int nw,
    const uint64_t *pool_W,
    const uint64_t *on_m,
    const uint64_t *off_m,
    int na,
    const int *A_sigs,
    int nb,
    const int *B_sigs,
    uint64_t out_adj[64],
    uint64_t *out_col_s0,           /* [MAX_B_COLS] */
    uint64_t *out_col_s1            /* [MAX_B_COLS] */
) {
    if (na < 2 || na > 6 || nb < 0 || nb > 12) return 0;
    int n_cols = 1 << nb;
    memset(out_col_s0, 0, (size_t)n_cols * sizeof(uint64_t));
    memset(out_col_s1, 0, (size_t)n_cols * sizeof(uint64_t));
    memset(out_adj, 0, 64 * sizeof(uint64_t));

    for (int w = 0; w < nw; w++) {
        uint64_t c0 = off_m[w], c1 = on_m[w];
        uint64_t care = c0 | c1;
        if (!care) continue;

        /* Partition `care` across `A_sigs[0..na-1]` into `<= 64` non-empty `(alpha, amask)` pairs! */
        int act_a[64];
        uint64_t act_am[64];
        act_a[0] = 0;
        act_am[0] = care;
        int n_act_a = 1;
        for (int j = 0; j < na; j++) {
            uint64_t x = pool_W[(size_t)A_sigs[j] * nw + w];
            if (x == 0ULL) continue;
            int bit_a = 1 << j;
            if (x == ~0ULL) {
                for (int i = 0; i < n_act_a; i++) act_a[i] |= bit_a;
                continue;
            }
            uint64_t nx = ~x;
            int nxt_n = 0;
            int nxt_a[64];
            uint64_t nxt_m[64];
            for (int i = 0; i < n_act_a; i++) {
                uint64_t m0 = act_am[i] & nx;
                uint64_t m1 = act_am[i] & x;
                if (m0) { nxt_a[nxt_n] = act_a[i]; nxt_m[nxt_n] = m0; nxt_n++; }
                if (m1) { nxt_a[nxt_n] = act_a[i] | bit_a; nxt_m[nxt_n] = m1; nxt_n++; }
            }
            memcpy(act_a, nxt_a, (size_t)nxt_n * sizeof(int));
            memcpy(act_am, nxt_m, (size_t)nxt_n * sizeof(uint64_t));
            n_act_a = nxt_n;
        }

        /* Partition `care` across `B_sigs[0..nb-1]` into `<= 64` non-empty `(beta, bmask)` pairs! */
        int act_b[64];
        uint64_t act_bm[64];
        act_b[0] = 0;
        act_bm[0] = care;
        int n_act_b = 1;
        for (int j = 0; j < nb; j++) {
            uint64_t x = pool_W[(size_t)B_sigs[j] * nw + w];
            if (x == 0ULL) continue;
            int bit_b = 1 << j;
            if (x == ~0ULL) {
                for (int i = 0; i < n_act_b; i++) act_b[i] |= bit_b;
                continue;
            }
            uint64_t nx = ~x;
            int nxt_n = 0;
            int nxt_b[64];
            uint64_t nxt_m[64];
            for (int i = 0; i < n_act_b; i++) {
                uint64_t m0 = act_bm[i] & nx;
                uint64_t m1 = act_bm[i] & x;
                if (m0) { nxt_b[nxt_n] = act_b[i]; nxt_m[nxt_n] = m0; nxt_n++; }
                if (m1) { nxt_b[nxt_n] = act_b[i] | bit_b; nxt_m[nxt_n] = m1; nxt_n++; }
            }
            memcpy(act_b, nxt_b, (size_t)nxt_n * sizeof(int));
            memcpy(act_bm, nxt_m, (size_t)nxt_n * sizeof(uint64_t));
            n_act_b = nxt_n;
        }

        for (int ib = 0; ib < n_act_b; ib++) {
            int beta = act_b[ib];
            uint64_t bm0 = act_bm[ib] & c0;
            uint64_t bm1 = act_bm[ib] & c1;
            uint64_t s0_acc = out_col_s0[beta];
            uint64_t s1_acc = out_col_s1[beta];
            for (int ia = 0; ia < n_act_a; ia++) {
                uint64_t am = act_am[ia];
                uint64_t abit = 1ULL << act_a[ia];
                if (am & bm0) s0_acc |= abit;
                if (am & bm1) s1_acc |= abit;
            }
            out_col_s0[beta] = s0_acc;
            out_col_s1[beta] = s1_acc;
        }
    }

    for (int beta = 0; beta < n_cols; beta++) {
        uint64_t m0 = out_col_s0[beta];
        uint64_t m1 = out_col_s1[beta];
        if (m0 & m1) return 0; /* `(alpha, beta)` collision -> `A U B` does not determine `y_m` */
        if (!m0 || !m1) continue;
        uint64_t t0 = m0;
        while (t0) {
            int a = __builtin_ctzll(t0);
            out_adj[a] |= m1;
            t0 &= t0 - 1ULL;
        }
        uint64_t t1 = m1;
        while (t1) {
            int a = __builtin_ctzll(t1);
            out_adj[a] |= m0;
            t1 &= t1 - 1ULL;
        }
    }
    return 1;
}

int atg_resynth_multi_output_box(
    int K,                              /* 2 .. 14 */
    const int *in_arr,                  /* [K] */
    int M,                              /* 1 .. MAX_BOX_OUTS */
    const uint64_t *target_on,          /* [M * nw] */
    const uint64_t *target_off,         /* [M * nw] */
    const int *out_req,                 /* [M] */
    const uint8_t *out_allow_inv,       /* [M] */
    int is_size,
    int budget_max,                     /* N_old - 1 */
    int *out_n_gates,
    int *out_gate_k,                    /* [budget_max] */
    int *out_gate_ins,                  /* [budget_max * 6] */
    uint64_t *out_gate_tt,              /* [budget_max] */
    int *out_y_sig,                     /* [M] */
    int *out_y_inv                      /* [M] */
) {
    if (K < 2 || K > MAX_K_BOX || M < 1 || M > MAX_BOX_OUTS || budget_max < 0) return 0;
    int nw = (K <= 6) ? 1 : (1 << (K - 6));
    uint64_t valid_w0 = (K < 6) ? ((1ULL << (1 << K)) - 1ULL) : ~0ULL;

    uint64_t *pool_W = (uint64_t *)malloc(((size_t)(MAX_POOL_SIG + 4) * nw + 2 * MAX_B_COLS) * sizeof(uint64_t));
    if (!pool_W) return 0;
    uint64_t *tmp_on   = pool_W + (size_t)MAX_POOL_SIG * nw;
    uint64_t *tmp_off  = tmp_on + nw;
    uint64_t *work_on  = tmp_off + nw;
    uint64_t *work_off = work_on + nw;
    uint64_t *col_s0   = work_off + nw;
    uint64_t *col_s1   = col_s0 + MAX_B_COLS;
    init_basis_waveforms(K, nw, valid_w0, pool_W);

    int sig_arr[MAX_POOL_SIG];
    for (int j = 0; j < K; j++) sig_arr[j] = in_arr[j];
    int n_pool = K;
    int n_gates = 0;

    uint8_t resolved[MAX_BOX_OUTS];
    memset(resolved, 0, sizeof(resolved));
    uint8_t po_claimed[MAX_POOL_SIG];
    memset(po_claimed, 0, sizeof(po_claimed));

    /* Track each output's active reduced support `act_supp[m][0 .. act_cnt[m]-1]` */
    int act_supp[MAX_BOX_OUTS][MAX_K_BOX + 4];
    int act_cnt[MAX_BOX_OUTS];

    /* Compute initial minimized cut-input support for every output `m` */
    for (int m = 0; m < M; m++) {
        const uint64_t *on_m  = target_on  + (size_t)m * nw;
        const uint64_t *off_m = target_off + (size_t)m * nw;
        for (int i = 0; i < nw; i++) {
            if (on_m[i] & off_m[i]) { free(pool_W); return 0; }
        }
        memcpy(work_on, on_m, (size_t)nw * sizeof(uint64_t));
        memcpy(work_off, off_m, (size_t)nw * sizeof(uint64_t));

        /* Order arrival-illegal cut inputs first so we drop them if redundant */
        int ord[MAX_K_BOX];
        int p = 0;
        for (int j = 0; j < K; j++) if (!is_size && in_arr[j] + 1 > out_req[m]) ord[p++] = j;
        for (int j = 0; j < K; j++) if (is_size || in_arr[j] + 1 <= out_req[m]) ord[p++] = j;

        int kept = (1 << K) - 1;
        for (int idx = 0; idx < K; idx++) {
            int j = ord[idx];
            flip_cut_var_words(j, nw, work_on, tmp_on);
            int conf = 0;
            for (int w = 0; w < nw; w++) {
                if (tmp_on[w] & work_off[w]) { conf = 1; break; }
            }
            if (!conf) {
                flip_cut_var_words(j, nw, work_off, tmp_off);
                for (int w = 0; w < nw; w++) {
                    work_on[w] |= tmp_on[w];
                    work_off[w] |= tmp_off[w];
                }
                kept &= ~(1 << j);
            }
        }
        int sc = 0;
        for (int j = 0; j < K; j++) if ((kept >> j) & 1) act_supp[m][sc++] = j;
        act_cnt[m] = sc;
    }

    for (int outer_iter = 0; outer_iter < MAX_POOL_SIG; outer_iter++) {
        /* ----------------------------------------------------------------
         * PHASE A: Close all `0`-LUT and `1`-LUT outputs over current `P`!
         * (Loop until fixed point because each newly closed `1`-LUT output
         * joins `P` and can immediately close dependent sibling outputs!)
         * ---------------------------------------------------------------- */
        int progress = 1;
        while (progress) {
            progress = 0;

            /* A1. `0`-LUT wire / complement / constant resolutions */
            for (int m = 0; m < M; m++) {
                if (resolved[m]) continue;
                const uint64_t *on_m  = target_on  + (size_t)m * nw;
                const uint64_t *off_m = target_off + (size_t)m * nw;

                int any_on = 0, any_off = 0;
                for (int w = 0; w < nw; w++) {
                    if (on_m[w]) any_on = 1;
                    if (off_m[w]) any_off = 1;
                }
                if (!any_on && out_allow_inv[m]) {
                    out_y_sig[m] = -1; out_y_inv[m] = 0; resolved[m] = 1; progress = 1; continue;
                }
                if (!any_off && out_allow_inv[m]) {
                    out_y_sig[m] = -2; out_y_inv[m] = 0; resolved[m] = 1; progress = 1; continue;
                }

                for (int s = 0; s < n_pool; s++) {
                    /* Chip POs (`!out_allow_inv[m]`) must own a distinct synthesized `.names` node (`s >= K`, unclaimed by another PO) */
                    if (!out_allow_inv[m] && (s < K || po_claimed[s])) continue;
                    if (!is_size && sig_arr[s] > out_req[m]) continue;
                    const uint64_t *ws = pool_W + (size_t)s * nw;
                    int eq_pos = 1, eq_neg = out_allow_inv[m] ? 1 : 0;
                    for (int w = 0; w < nw; w++) {
                        if ((ws[w] & off_m[w]) || ((~ws[w]) & on_m[w])) eq_pos = 0;
                        if (eq_neg && ((ws[w] & on_m[w]) || ((~ws[w]) & off_m[w]))) eq_neg = 0;
                        if (!eq_pos && !eq_neg) break;
                    }
                    if (eq_pos) {
                        out_y_sig[m] = s; out_y_inv[m] = 0; resolved[m] = 1;
                        if (!out_allow_inv[m]) po_claimed[s] = 1U;
                        progress = 1; break;
                    }
                    if (eq_neg) {
                        out_y_sig[m] = s; out_y_inv[m] = 1; resolved[m] = 1; progress = 1; break;
                    }
                }
            }

            /* A2. `1`-LUT closure (direct active_supp `<= 6`, or fiber-cofactor with `0..3` derived signals!) */
            for (int m = 0; m < M; m++) {
                if (resolved[m]) continue;
                if (n_gates + 1 > budget_max) continue;

                const uint64_t *on_m  = target_on  + (size_t)m * nw;
                const uint64_t *off_m = target_off + (size_t)m * nw;
                int gk = 0, gins[6] = {0, 0, 0, 0, 0, 0};
                uint64_t gtt = 0ULL;
                int found_1lut = 0;

                /* Fast check 1: `act_cnt[m] <= 6` and all arrival-legal! */
                if (act_cnt[m] <= 6) {
                    int ok_arr = 1;
                    for (int i = 0; i < act_cnt[m]; i++) {
                        if (!is_size && sig_arr[act_supp[m][i]] + 1 > out_req[m]) ok_arr = 0;
                    }
                    if (ok_arr) {
                        uint64_t s0 = 0ULL, s1 = 0ULL;
                        int kt = act_cnt[m];
                        for (int w = 0; w < nw; w++) {
                            uint64_t c0 = off_m[w], c1 = on_m[w];
                            if (!(c0 | c1)) continue;
                            uint64_t cur0[64], cur1[64];
                            cur0[0] = c0; cur1[0] = c1;
                            for (int p = 0; p < kt; p++) {
                                uint64_t x = pool_W[(size_t)act_supp[m][p] * nw + w], nx = ~x;
                                int half = 1 << p;
                                for (int c = half - 1; c >= 0; c--) {
                                    uint64_t v0 = cur0[c], v1 = cur1[c];
                                    cur0[c + half] = v0 & x; cur0[c] = v0 & nx;
                                    cur1[c + half] = v1 & x; cur1[c] = v1 & nx;
                                }
                            }
                            for (int c = 0; c < (1 << kt); c++) {
                                if (cur0[c]) s0 |= (1ULL << c);
                                if (cur1[c]) s1 |= (1ULL << c);
                            }
                        }
                        if ((s0 & s1) == 0ULL) {
                            gk = kt;
                            for (int p = 0; p < kt; p++) gins[p] = act_supp[m][p];
                            gtt = s1;
                            found_1lut = 1;
                        }
                    }
                }

                /* Fast check 2: Fiber-cofactor test with `r = 0, 1, 2` derived signals from `K .. n_pool - 1` */
                if (!found_1lut) {
                    int ord1[MAX_K_BOX], ord2[MAX_K_BOX];
                    int p1 = 0, p2 = 0;
                    for (int j = 0; j < K; j++) if (!is_size && sig_arr[j] + 1 > out_req[m]) ord1[p1++] = j;
                    for (int j = 0; j < K; j++) if (is_size || sig_arr[j] + 1 <= out_req[m]) ord1[p1++] = j;
                    for (int j = 0; j < K; j++) if (!is_size && sig_arr[j] + 1 > out_req[m]) ord2[p2++] = j;
                    for (int j = K - 1; j >= 0; j--) if (is_size || sig_arr[j] + 1 <= out_req[m]) ord2[p2++] = j;

                    found_1lut = try_fiber_cofactor_1lut(K, nw, pool_W, sig_arr, is_size, out_req[m], on_m, off_m, 0, NULL, ord1, &gk, gins, &gtt);
                    if (!found_1lut) {
                        found_1lut = try_fiber_cofactor_1lut(K, nw, pool_W, sig_arr, is_size, out_req[m], on_m, off_m, 0, NULL, ord2, &gk, gins, &gtt);
                    }
                    int n_der = n_pool - K;
                    for (int d1 = n_pool - 1; d1 >= K && !found_1lut; d1--) {
                        int e1[1] = {d1};
                        found_1lut = try_fiber_cofactor_1lut(K, nw, pool_W, sig_arr, is_size, out_req[m], on_m, off_m, 1, e1, ord1, &gk, gins, &gtt);
                    }
                    if (!found_1lut && n_der >= 2) {
                        int pairs_tried = 0;
                        for (int d1 = n_pool - 1; d1 >= K && !found_1lut && pairs_tried < 28; d1--) {
                            for (int d2 = d1 - 1; d2 >= K && !found_1lut && pairs_tried < 28; d2--) {
                                int e2[2] = {d1, d2};
                                pairs_tried++;
                                found_1lut = try_fiber_cofactor_1lut(K, nw, pool_W, sig_arr, is_size, out_req[m], on_m, off_m, 2, e2, ord1, &gk, gins, &gtt);
                            }
                        }
                    }
                }

                if (found_1lut && n_pool < MAX_POOL_SIG) {
                    int new_sig = n_pool++;
                    const uint64_t *ip[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
                    int max_in_arr = 0;
                    for (int p = 0; p < gk; p++) {
                        ip[p] = pool_W + (size_t)gins[p] * nw;
                        if (sig_arr[gins[p]] > max_in_arr) max_in_arr = sig_arr[gins[p]];
                    }
                    eval_lut6_box(gk, ip, gtt, nw, valid_w0, pool_W + (size_t)new_sig * nw);
                    sig_arr[new_sig] = (gk == 0) ? 0 : (1 + max_in_arr);

                    out_gate_k[n_gates] = gk;
                    for (int p = 0; p < 6; p++) out_gate_ins[n_gates * 6 + p] = (p < gk) ? gins[p] : 0;
                    out_gate_tt[n_gates] = gtt;
                    n_gates++;

                    out_y_sig[m] = new_sig;
                    out_y_inv[m] = 0;
                    if (!out_allow_inv[m]) po_claimed[new_sig] = 1U;
                    resolved[m] = 1;
                    progress = 1;
                }
            }
        }

        /* Check if all `M` outputs are resolved! */
        int n_unres = 0;
        for (int m = 0; m < M; m++) if (!resolved[m]) n_unres++;
        if (n_unres == 0) {
            *out_n_gates = n_gates;
            free(pool_W);
            return (n_gates <= budget_max) ? 1 : 0;
        }

        /* Need at least `1` encoder + `1` output gate = `2` gates to make progress */
        if (n_gates + 2 > budget_max || n_pool + 2 >= MAX_POOL_SIG) {
            free(pool_W);
            return 0;
        }

        /* ----------------------------------------------------------------
         * PHASE B: Rank active signals & synthesize best shared encoder(s)!
         * ---------------------------------------------------------------- */
        int sig_freq[MAX_POOL_SIG];
        memset(sig_freq, 0, sizeof(sig_freq));
        int min_unres_req = 1000000;
        for (int m = 0; m < M; m++) {
            if (resolved[m]) continue;
            if (out_req[m] < min_unres_req) min_unres_req = out_req[m];
            for (int i = 0; i < act_cnt[m]; i++) {
                sig_freq[act_supp[m][i]]++;
            }
        }

        /* Build up to `48` diverse candidate 6-tuples `A` from unresolved active supports & top global signals */
        int cand_A[48][6];
        int cand_na[48];
        int n_cand_A = 0;

        /* Helper macro-like lambda via inline loop to push deduplicated sorted `A` */
        #define PUSH_CAND_A(arr_ptr, len_val) do { \
            int _na = (len_val); \
            if (_na >= 3 && _na <= 6 && n_cand_A < 48) { \
                int _tmp[6]; \
                for (int _q = 0; _q < _na; _q++) _tmp[_q] = (arr_ptr)[_q]; \
                for (int _a = 0; _a < _na; _a++) \
                    for (int _b = _a + 1; _b < _na; _b++) \
                        if (_tmp[_b] < _tmp[_a]) { int _t = _tmp[_a]; _tmp[_a] = _tmp[_b]; _tmp[_b] = _t; } \
                int _dup = 0; \
                for (int _c = 0; _c < n_cand_A; _c++) { \
                    if (cand_na[_c] == _na && memcmp(cand_A[_c], _tmp, (size_t)_na * sizeof(int)) == 0) { _dup = 1; break; } \
                } \
                if (!_dup) { \
                    memcpy(cand_A[n_cand_A], _tmp, (size_t)_na * sizeof(int)); \
                    cand_na[n_cand_A++] = _na; \
                } \
            } \
        } while (0)

        /* 1. From each unresolved output's `act_supp[m]`, generate sharing, cascade (`s >= K` first!), earliest, & sliding 6-subsets */
        for (int m = 0; m < M && n_cand_A < 40; m++) {
            if (resolved[m] || act_cnt[m] < 4) continue;
            int tmp_s[MAX_K_BOX + 4];
            int sc = 0;
            for (int i = 0; i < act_cnt[m]; i++) {
                int s = act_supp[m][i];
                if (is_size || sig_arr[s] + 2 <= out_req[m]) tmp_s[sc++] = s;
            }
            if (sc < 4) continue;

            /* (a) Highest multi-output sharing first */
            for (int i = 0; i < sc; i++) {
                for (int j = i + 1; j < sc; j++) {
                    int si = tmp_s[i], sj = tmp_s[j];
                    if (sig_freq[sj] > sig_freq[si] || (sig_freq[sj] == sig_freq[si] && sig_arr[sj] < sig_arr[si])) {
                        tmp_s[i] = sj; tmp_s[j] = si;
                    }
                }
            }
            int na0 = (sc >= 6) ? 6 : sc;
            PUSH_CAND_A(tmp_s, na0);

            /* (b) Cascade-priority: include synthesized encoders `s >= K` first so multi-level cascades `e_1 -> e_2 -> y` connect! */
            int casc_s[MAX_K_BOX + 4];
            int csc = 0;
            for (int i = 0; i < sc; i++) if (tmp_s[i] >= K) casc_s[csc++] = tmp_s[i];
            for (int i = 0; i < sc; i++) if (tmp_s[i] <  K) casc_s[csc++] = tmp_s[i];
            PUSH_CAND_A(casc_s, na0);
            if (csc > 6) {
                /* Sliding windows keeping derived encoders `s >= K` pinned at front! */
                int n_pinned = 0;
                while (n_pinned < csc && casc_s[n_pinned] >= K && n_pinned < 3) n_pinned++;
                int rem_slots = 6 - n_pinned;
                int rem_pool = csc - n_pinned;
                for (int off = 1; off < rem_pool && n_cand_A < 40; off++) {
                    int win[6];
                    for (int q = 0; q < n_pinned; q++) win[q] = casc_s[q];
                    for (int q = 0; q < rem_slots; q++) win[n_pinned + q] = casc_s[n_pinned + ((off + q) % rem_pool)];
                    PUSH_CAND_A(win, 6);
                }
            }

            /* (d) 1-Swap Conflict-Edge Steepest-Descent Bound-Set Discovery (`O(|A|*|B|)` for non-contiguous `A`!) */
            if (sc > 6 && sc <= 18 && M <= 6 && outer_iter < 3 && n_cand_A < 38) {
                int cur_a[6], cur_b[12];
                for (int q = 0; q < 6; q++) cur_a[q] = casc_s[q];
                int nb_sd = sc - 6;
                for (int q = 0; q < nb_sd; q++) cur_b[q] = casc_s[6 + q];

                uint64_t sd_adj[64];
                int cur_edges = 999999;
                if (build_conflict_graph_64(
                    nw, pool_W, target_on + (size_t)m * nw, target_off + (size_t)m * nw,
                    6, cur_a, nb_sd, cur_b, sd_adj, col_s0, col_s1
                )) {
                    uint64_t dummy_tt = 0ULL;
                    if (two_color_64(sd_adj, &dummy_tt)) {
                        PUSH_CAND_A(cur_a, 6);
                        cur_edges = 0;
                    } else {
                        cur_edges = 0;
                        for (int a = 0; a < 64; a++) cur_edges += __builtin_popcountll(sd_adj[a]);
                    }
                }
                int max_sd_steps = (sc <= 15) ? 4 : 2;
                for (int step_sd = 0; step_sd < max_sd_steps && cur_edges > 0; step_sd++) {
                    int best_ia = -1, best_ib = -1, best_e = cur_edges;
                    int found_bip = 0;
                    /* Keep pinned `s >= K` encoders in `cur_a` if `< 3` */
                    for (int ia = 0; ia < 6 && !found_bip; ia++) {
                        if (cur_a[ia] >= K) continue;
                        for (int ib = 0; ib < nb_sd; ib++) {
                            int ta = cur_a[ia]; cur_a[ia] = cur_b[ib]; cur_b[ib] = ta;
                            if (build_conflict_graph_64(
                                nw, pool_W, target_on + (size_t)m * nw, target_off + (size_t)m * nw,
                                6, cur_a, nb_sd, cur_b, sd_adj, col_s0, col_s1
                            )) {
                                uint64_t dummy_tt = 0ULL;
                                if (two_color_64(sd_adj, &dummy_tt)) {
                                    PUSH_CAND_A(cur_a, 6);
                                    best_ia = ia; best_ib = ib; best_e = 0;
                                    found_bip = 1;
                                    ta = cur_a[ia]; cur_a[ia] = cur_b[ib]; cur_b[ib] = ta;
                                    break;
                                }
                                int ec = 0;
                                for (int a = 0; a < 64; a++) ec += __builtin_popcountll(sd_adj[a]);
                                if (ec < best_e) { best_e = ec; best_ia = ia; best_ib = ib; }
                            }
                            ta = cur_a[ia]; cur_a[ia] = cur_b[ib]; cur_b[ib] = ta;
                        }
                    }
                    if (best_ia < 0) break;
                    int ta = cur_a[best_ia]; cur_a[best_ia] = cur_b[best_ib]; cur_b[best_ib] = ta;
                    cur_edges = best_e;
                    PUSH_CAND_A(cur_a, 6);
                }
            }
        }

        /* 2. Global top-8 shared signals -> combinations of 6 */
        int top8[10], n_top = 0;
        for (int pass = 0; pass < 8; pass++) {
            int best_s = -1, best_f = 0;
            for (int s = 0; s < n_pool; s++) {
                if (!is_size && sig_arr[s] + 2 > min_unres_req) continue;
                int used = 0;
                for (int k = 0; k < n_top; k++) if (top8[k] == s) used = 1;
                if (!used && sig_freq[s] > best_f) { best_f = sig_freq[s]; best_s = s; }
            }
            if (best_s < 0) break;
            top8[n_top++] = best_s;
        }
        if (n_top >= 6 && n_cand_A < 48) {
            for (int skip1 = n_top - 1; skip1 >= 0 && n_cand_A < 48; skip1--) {
                int win6[6], p = 0;
                for (int i = 0; i < n_top && p < 6; i++) if (i != skip1) win6[p++] = top8[i];
                if (p == 6) PUSH_CAND_A(win6, 6);
            }
        }
        #undef PUSH_CAND_A

        /* Evaluate all candidate `A` sets for `1`-encoder (`chi <= 2` or `XOR`) and `2`-encoder (`chi <= 4`) */
        int best_score = 0;
        int best_n_enc = 0;
        int best_na = 0;
        int best_A[6] = {0, 0, 0, 0, 0, 0};
        uint64_t best_tt1 = 0ULL, best_tt2 = 0ULL;
        uint8_t best_helped[MAX_BOX_OUTS];
        memset(best_helped, 0, sizeof(best_helped));

        for (int ci = 0; ci < n_cand_A; ci++) {
            int na = cand_na[ci];
            const int *A_cur = cand_A[ci];
            int enc_arr = 1;
            for (int j = 0; j < na; j++) {
                if (1 + sig_arr[A_cur[j]] > enc_arr) enc_arr = 1 + sig_arr[A_cur[j]];
            }

            /* Build per-output conflict graphs `adj_per_m[m][64]` for eligible unresolved outputs */
            uint64_t adj_m[MAX_BOX_OUTS][64];
            uint8_t elig[MAX_BOX_OUTS];
            int shrink_1[MAX_BOX_OUTS], closes_1[MAX_BOX_OUTS];
            memset(elig, 0, sizeof(elig));

            for (int m = 0; m < M; m++) {
                if (resolved[m]) continue;
                if (!is_size && enc_arr + 1 > out_req[m]) continue;

                int B_m[MAX_K_BOX + 4];
                int nb = 0, overlap = 0;
                for (int i = 0; i < act_cnt[m]; i++) {
                    int s = act_supp[m][i];
                    int in_a = 0;
                    for (int j = 0; j < na; j++) if (A_cur[j] == s) { in_a = 1; break; }
                    if (in_a) overlap++;
                    else B_m[nb++] = s;
                }
                if (overlap < 2 || nb > 12) continue;

                if (build_conflict_graph_64(
                    nw, pool_W,
                    target_on + (size_t)m * nw, target_off + (size_t)m * nw,
                    na, A_cur, nb, B_m, adj_m[m], col_s0, col_s1
                )) {
                    elig[m] = 1U;
                    shrink_1[m] = overlap - 1;
                    closes_1[m] = (nb + 1 <= 6) ? 1 : 0;
                }
            }

            /* 1-Encoder Joint Bipartite 2-Coloring (`chi <= 2`) */
            uint64_t u_adj[64];
            memset(u_adj, 0, sizeof(u_adj));
            uint64_t ett1 = 0ULL;
            uint8_t helped1[MAX_BOX_OUTS];
            memset(helped1, 0, sizeof(helped1));
            int score1 = 0;

            /* Greedily add immediate-closing outputs first, then deep support-shrinking outputs */
            for (int tier = 1; tier >= 0; tier--) {
                for (int m = 0; m < M; m++) {
                    if (!elig[m] || closes_1[m] != tier) continue;
                    uint64_t trial_adj[64];
                    for (int a = 0; a < 64; a++) trial_adj[a] = u_adj[a] | adj_m[m][a];
                    uint64_t t_tt = 0ULL;
                    if (two_color_64(trial_adj, &t_tt)) {
                        memcpy(u_adj, trial_adj, sizeof(u_adj));
                        ett1 = t_tt;
                        helped1[m] = 1U;
                        score1 += closes_1[m] ? (120 + 10 * shrink_1[m]) : (15 * shrink_1[m]);
                    }
                }
            }
            if (score1 > best_score) {
                best_score = score1;
                best_n_enc = 1;
                best_na = na;
                memcpy(best_A, A_cur, (size_t)na * sizeof(int));
                best_tt1 = ett1;
                memcpy(best_helped, helped1, sizeof(helped1));
            }

            /* 2-Encoder Joint DSATUR 4-Coloring (`chi <= 4`) when budget allows `n_gates + 3 <= budget_max` */
            if (n_gates + 3 <= budget_max) {
                memset(u_adj, 0, sizeof(u_adj));
                uint64_t e1_4 = 0ULL, e2_4 = 0ULL;
                uint8_t helped2[MAX_BOX_OUTS];
                memset(helped2, 0, sizeof(helped2));
                int score2 = -90; /* pay penalty for extra encoder LUT unless it closes >= 2 outputs or shrinks >= 7 vars */
                int any_h2 = 0;
                for (int m = 0; m < M; m++) {
                    if (!elig[m] || shrink_1[m] < 2) continue; /* need overlap >= 3 so `overlap - 2 >= 1`! */
                    int nb_rem = act_cnt[m] - (shrink_1[m] + 1);
                    int closes2 = (nb_rem + 2 <= 6) ? 1 : 0;
                    uint64_t trial_adj[64];
                    for (int a = 0; a < 64; a++) trial_adj[a] = u_adj[a] | adj_m[m][a];
                    uint64_t t1 = 0ULL, t2 = 0ULL;
                    if (four_color_dsatur_64(trial_adj, &t1, &t2)) {
                        memcpy(u_adj, trial_adj, sizeof(u_adj));
                        e1_4 = t1; e2_4 = t2;
                        helped2[m] = 1U;
                        any_h2 = 1;
                        score2 += closes2 ? (115 + 10 * (shrink_1[m] - 1)) : (14 * (shrink_1[m] - 1));
                    }
                }
                if (any_h2 && score2 > best_score) {
                    best_score = score2;
                    best_n_enc = 2;
                    best_na = na;
                    memcpy(best_A, A_cur, (size_t)na * sizeof(int));
                    best_tt1 = e1_4;
                    best_tt2 = e2_4;
                    memcpy(best_helped, helped2, sizeof(helped2));
                }
            }
        }

        if (best_n_enc == 0 || best_score <= 0) {
            free(pool_W);
            return 0;
        }

        /* Commit the winning `1` or `2` shared chromatic quotient encoders into `pool_W` & update `act_supp`! */
        int new_enc_ids[2] = {-1, -1};
        uint64_t enc_tts[2] = {best_tt1, best_tt2};
        const uint64_t *aip[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
        int max_a_arr = 0;
        for (int j = 0; j < best_na; j++) {
            aip[j] = pool_W + (size_t)best_A[j] * nw;
            if (sig_arr[best_A[j]] > max_a_arr) max_a_arr = sig_arr[best_A[j]];
        }

        for (int ei = 0; ei < best_n_enc; ei++) {
            int esig = n_pool++;
            new_enc_ids[ei] = esig;
            eval_lut6_box(best_na, aip, enc_tts[ei], nw, valid_w0, pool_W + (size_t)esig * nw);
            sig_arr[esig] = 1 + max_a_arr;

            out_gate_k[n_gates] = best_na;
            for (int j = 0; j < 6; j++) out_gate_ins[n_gates * 6 + j] = (j < best_na) ? best_A[j] : 0;
            out_gate_tt[n_gates] = enc_tts[ei];
            n_gates++;
        }

        /* Shrink `act_supp[m]` for every output `m` covered by this shared quotient encoder! */
        for (int m = 0; m < M; m++) {
            if (resolved[m] || !best_helped[m]) continue;
            int next_s[MAX_K_BOX + 4];
            int nsc = 0;
            for (int ei = 0; ei < best_n_enc; ei++) next_s[nsc++] = new_enc_ids[ei];
            for (int i = 0; i < act_cnt[m]; i++) {
                int s = act_supp[m][i];
                int in_a = 0;
                for (int j = 0; j < best_na; j++) if (best_A[j] == s) { in_a = 1; break; }
                if (!in_a) next_s[nsc++] = s;
            }
            memcpy(act_supp[m], next_s, (size_t)nsc * sizeof(int));
            act_cnt[m] = nsc;
        }
    }

    free(pool_W);
    return 0;
}


/* ============================================================================
 * 4. `atg_eval_1m_chip_vectors`: IN-RAM `1,048,576`-VECTOR (`n_words = 16,384`)
 *    STRUCTURED + UNIFORM CHIP SIMULATOR (1,048,576-VECTOR DENSE `SDC+ODC`)
 * ============================================================================ */
static inline uint64_t splitmix64_vec(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

int atg_eval_1m_chip_vectors(
    int n_pi,
    int n_nodes,
    int n_words,                    /* e.g. 16384 = 1,048,576 vectors (`128 KB` per wire) */
    const int *fanin_cnt,           /* [n_nodes] */
    const int *fanins,              /* [n_nodes * 6] */
    const uint64_t *lut_tt,         /* [n_nodes] */
    uint64_t *out_sim               /* [(n_pi + n_nodes) * n_words] */
) {
    if (n_pi < 1 || n_nodes < 0 || n_words <= 0) return 0;

    /*
     * Seed Primary Inputs `0 .. n_pi - 1`:
     *   - Words `0 .. min(511, n_words-1)`: Structured arithmetic / MUX / priority / voter corner cases:
     *       * all-0, all-1, walking-1, walking-0, prefix-1 thermometers (critical for `max`, `priority`,
     *         `arbiter`, `div`, `sqrt`, `bar`!), sparse weight-2/4 (`a & b`), dense weight-60 (`a | b`),
     *         and sub-bus arithmetic carry boundaries!
     *   - Remaining words (`512 .. n_words - 1`): Deterministic SplitMix64 uniform random vectors!
     */
    int n_struct = (n_words > 512) ? 512 : (n_words / 2);
    uint64_t rng = 0x243F6A8885A308D3ULL ^ ((uint64_t)n_pi << 16) ^ (uint64_t)n_words;

    for (int j = 0; j < n_pi; j++) {
        uint64_t *dst = out_sim + (size_t)j * n_words;
        for (int w = 0; w < n_struct; w++) {
            int mode = w & 7;
            uint64_t a = splitmix64_vec(&rng);
            uint64_t b = splitmix64_vec(&rng);
            uint64_t c = splitmix64_vec(&rng);
            if (mode == 0) {
                /* Walking-1 & walking-0 across PI index `j` */
                int base_ln = (w * 8 + j) & 63;
                dst[w] = (w & 8) ? ~(1ULL << base_ln) : (1ULL << base_ln);
            } else if (mode == 1) {
                /* Thermometer / prefix-ones across PIs (hits comparators, priority encoders, arbiters, dividers!) */
                int thresh = ((w >> 3) * n_pi) / 64;
                dst[w] = (j < thresh) ? ~0ULL : ((j == thresh) ? a : 0ULL);
            } else if (mode == 2) {
                /* Low-Hamming-weight (~12.5% ones) */
                dst[w] = a & b & c;
            } else if (mode == 3) {
                /* High-Hamming-weight (~87.5% ones) */
                dst[w] = a | b | c;
            } else if (mode == 4) {
                /* Voter ~50% balanced threshold band (`popcount` near `n_pi / 2`) */
                dst[w] = (a & b) | (a & c) | (b & c);
            } else if (mode == 5) {
                /* Repeating byte / nibble patterns (hits barrel shifters & word-aligned datapaths!) */
                dst[w] = ((j & 7) == ((w >> 3) & 7)) ? a : ((w & 16) ? ~0ULL : 0ULL);
            } else {
                dst[w] = a;
            }
        }
        for (int w = n_struct; w < n_words; w++) {
            dst[w] = splitmix64_vec(&rng);
        }
    }

    /* Forward topological evaluation across all `n_words` (`1,048,576` vectors) */
    for (int ni = 0; ni < n_nodes; ni++) {
        int k = fanin_cnt[ni];
        const uint64_t *ip[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
        for (int j = 0; j < k; j++) {
            ip[j] = out_sim + (size_t)fanins[ni * 6 + j] * n_words;
        }
        eval_lut6_box(k, ip, lut_tt[ni], n_words, ~0ULL, out_sim + (size_t)(n_pi + ni) * n_words);
    }
    return 1;
}

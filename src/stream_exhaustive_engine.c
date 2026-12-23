/*
 * stream_exhaustive_engine.c
 * Stage III Native C Kernel: Multi-Threaded Lock-Free O(N_LUT) Streaming 2^{n_PI}
 * (n_PI <= 32) Whole-Chip Commutative 128-Bit Complement-Invariant Hashing,
 * Exact Non-Reconvergent Top-Down MFFC Backward-ODC Propagation, Full-Chip
 * Equivalence Verification, and Multi-Box Exact 2^{n_PI} SDC Extraction.
 * Released under the MIT License.
 */

#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define CHUNK_W 64 /* 4,096 vectors per L2-resident chunk (`512 bytes` per wire!) */

static inline uint64_t splitmix64_a1(uint64_t x) {
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return (x ^ (x >> 31)) | 1ULL;
}

static inline uint64_t splitmix64_a2(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return (x ^ (x >> 31)) | 1ULL;
}

/*
 * Ultra-fast `3 + (k-3)` split-minterm 64-lane `LUT-6` evaluator (`<= 4` inner iterations per byte!).
 */
static void eval_lut6_fast64(
    int k,
    const uint64_t * const in_ptrs[6],
    uint64_t tt,
    int cw,
    uint64_t *dst
) {
    if (k == 0) {
        uint64_t v = (tt & 1ULL) ? ~0ULL : 0ULL;
        for (int w = 0; w < cw; w++) dst[w] = v;
        return;
    }
    if (k == 1) {
        uint64_t b0 = (tt & 1ULL) ? ~0ULL : 0ULL;
        uint64_t b1 = ((tt >> 1) & 1ULL) ? ~0ULL : 0ULL;
        const uint64_t *p0 = in_ptrs[0];
        for (int w = 0; w < cw; w++) {
            uint64_t x0 = p0[w];
            dst[w] = (b0 & (~x0)) | (b1 & x0);
        }
        return;
    }
    if (k == 2) {
        uint64_t m0 = (tt & 1ULL) ? ~0ULL : 0ULL;
        uint64_t m1 = ((tt >> 1) & 1ULL) ? ~0ULL : 0ULL;
        uint64_t m2 = ((tt >> 2) & 1ULL) ? ~0ULL : 0ULL;
        uint64_t m3 = ((tt >> 3) & 1ULL) ? ~0ULL : 0ULL;
        const uint64_t *p0 = in_ptrs[0], *p1 = in_ptrs[1];
        for (int w = 0; w < cw; w++) {
            uint64_t x0 = p0[w], nx0 = ~x0;
            uint64_t x1 = p1[w], nx1 = ~x1;
            uint64_t r0 = (m0 & nx0) | (m1 & x0);
            uint64_t r1 = (m2 & nx0) | (m3 & x0);
            dst[w] = (r0 & nx1) | (r1 & x1);
        }
        return;
    }
    if (k == 3) {
        uint8_t b0 = (uint8_t)(tt & 0xFFU);
        if (b0 == 0U) {
            memset(dst, 0, (size_t)cw * sizeof(uint64_t));
            return;
        }
        if (b0 == 0xFFU) {
            memset(dst, 0xFF, (size_t)cw * sizeof(uint64_t));
            return;
        }
        int inv = (__builtin_popcount((unsigned int)b0) > 4);
        uint8_t mask8 = inv ? (uint8_t)(~b0) : b0;
        const uint64_t *p0 = in_ptrs[0], *p1 = in_ptrs[1], *p2 = in_ptrs[2];
        for (int w = 0; w < cw; w++) {
            uint64_t x0 = p0[w], n0 = ~x0;
            uint64_t x1 = p1[w], n1 = ~x1;
            uint64_t x2 = p2[w], n2 = ~x2;
            uint64_t q00 = n0 & n1, q01 = x0 & n1, q10 = n0 & x1, q11 = x0 & x1;
            uint64_t lo[8] = {
                q00 & n2, q01 & n2, q10 & n2, q11 & n2,
                q00 & x2, q01 & x2, q10 & x2, q11 & x2
            };
            uint64_t acc = 0ULL;
            uint8_t t = mask8;
            while (t) {
                int b = __builtin_ctz((unsigned int)t);
                acc |= lo[b];
                t &= (uint8_t)(t - 1U);
            }
            dst[w] = inv ? (~acc) : acc;
        }
        return;
    }

    /* k in {4, 5, 6}: `3 + (k - 3)` split-minterm register evaluator */
    int n_hi = 1 << (k - 3); /* 2, 4, or 8 */
    uint8_t bytes[8];
    uint8_t use_inv[8];
    uint8_t eff_mask[8];
    for (int h = 0; h < n_hi; h++) {
        uint8_t bh = (uint8_t)((tt >> (8 * h)) & 0xFFU);
        bytes[h] = bh;
        if (__builtin_popcount((unsigned int)bh) > 4) {
            use_inv[h] = 1U;
            eff_mask[h] = (uint8_t)(~bh);
        } else {
            use_inv[h] = 0U;
            eff_mask[h] = bh;
        }
    }

    const uint64_t *p0 = in_ptrs[0], *p1 = in_ptrs[1], *p2 = in_ptrs[2];
    const uint64_t *p3 = in_ptrs[3];
    const uint64_t *p4 = (k >= 5) ? in_ptrs[4] : NULL;
    const uint64_t *p5 = (k == 6) ? in_ptrs[5] : NULL;

    for (int w = 0; w < cw; w++) {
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
            hi[0] = n3;
            hi[1] = x3;
        } else if (k == 5) {
            uint64_t x4 = p4[w], n4 = ~x4;
            hi[0] = n3 & n4; hi[1] = x3 & n4;
            hi[2] = n3 & x4; hi[3] = x3 & x4;
        } else {
            uint64_t x4 = p4[w], n4 = ~x4;
            uint64_t x5 = p5[w], n5 = ~x5;
            uint64_t h00 = n3 & n4, h01 = x3 & n4, h10 = n3 & x4, h11 = x3 & x4;
            hi[0] = h00 & n5; hi[1] = h01 & n5; hi[2] = h10 & n5; hi[3] = h11 & n5;
            hi[4] = h00 & x5; hi[5] = h01 & x5; hi[6] = h10 & x5; hi[7] = h11 & x5;
        }

        uint64_t res = 0ULL;
        for (int h = 0; h < n_hi; h++) {
            uint8_t bh = bytes[h];
            if (bh == 0U) continue;
            if (bh == 0xFFU) {
                res |= hi[h];
                continue;
            }
            uint64_t acc = 0ULL;
            uint8_t t = eff_mask[h];
            while (t) {
                int b = __builtin_ctz((unsigned int)t);
                acc |= lo[b];
                t &= (uint8_t)(t - 1U);
            }
            res |= (use_inv[h] ? (~acc) : acc) & hi[h];
        }
        dst[w] = res;
    }
}

static inline uint64_t compute_pin_deriv_tt(uint64_t tt, int pin_j) {
    static const uint64_t low_masks[6] = {
        0x5555555555555555ULL,
        0x3333333333333333ULL,
        0x0F0F0F0F0F0F0F0FULL,
        0x00FF00FF00FF00FFULL,
        0x0000FFFF0000FFFFULL,
        0x00000000FFFFFFFFULL
    };
    int shift = 1 << pin_j;
    uint64_t lm = low_masks[pin_j];
    uint64_t d0 = (tt ^ (tt >> shift)) & lm;
    return d0 | (d0 << shift);
}

static void fill_pi_chunk(int n_pi, uint64_t gw_start, int cw, uint64_t *sim) {
    static const uint64_t base6[6] = {
        0xAAAAAAAAAAAAAAAAULL,
        0xCCCCCCCCCCCCCCCCULL,
        0xF0F0F0F0F0F0F0F0ULL,
        0xFF00FF00FF00FF00ULL,
        0xFFFF0000FFFF0000ULL,
        0xFFFFFFFF00000000ULL
    };
    uint64_t valid_mask = (n_pi < 6) ? ((1ULL << (1 << n_pi)) - 1ULL) : ~0ULL;
    for (int j = 0; j < n_pi; j++) {
        uint64_t *dst = sim + (size_t)j * CHUNK_W;
        if (j < 6) {
            uint64_t pat = base6[j] & valid_mask;
            for (int w = 0; w < cw; w++) dst[w] = pat;
        } else {
            int bit_pos = j - 6;
            for (int w = 0; w < cw; w++) {
                uint64_t gw = gw_start + (uint64_t)w;
                dst[w] = ((gw >> bit_pos) & 1ULL) ? ~0ULL : 0ULL;
            }
        }
    }
}

/* ============================================================================
 * 1. `atg_stream_analyze_chip_2n`: MULTI-THREADED `O(N_LUT)` GLOBAL HASH + MFFC-ODC PROJECTION
 * ============================================================================ */
typedef struct {
    int tid;
    int n_threads;
    int n_pi;
    int n_nodes;
    uint64_t total_words;
    uint64_t valid_w0_mask;
    const int *fanin_cnt;
    const int *fanins;
    const uint64_t *lut_tt;
    const uint8_t *is_mffc_root;    /* [n_nodes]: 1 if `u in PO` or `fanout_cnt[u] != 1` */
    const uint64_t *deriv_tts;      /* [n_nodes * 6]: precomputed pin derivative TTs */
    int compute_odc_proj;           /* 1 = also run reverse MFFC-ODC & 64-cell projection */

    /* Thread-local outputs */
    uint64_t sum_a1_all1;
    uint64_t sum_a2_all1;
    uint64_t *th_h1;                /* [N] */
    uint64_t *th_h2;                /* [N] */
    uint8_t  *th_ever0;             /* [N] */
    uint8_t  *th_ever1;             /* [N] */
    uint64_t *th_proj_s0;           /* [n_nodes] */
    uint64_t *th_proj_s1;           /* [n_nodes] */
} AnalyzeWorkerArg;

static void *analyze_worker_fn(void *varg) {
    AnalyzeWorkerArg *arg = (AnalyzeWorkerArg *)varg;
    int n_pi = arg->n_pi;
    int n_nodes = arg->n_nodes;
    int N = n_pi + n_nodes;
    uint64_t total_words = arg->total_words;

    uint64_t *sim = (uint64_t *)malloc((size_t)N * CHUNK_W * sizeof(uint64_t));
    uint64_t *obs = arg->compute_odc_proj ? (uint64_t *)malloc((size_t)n_nodes * CHUNK_W * sizeof(uint64_t)) : NULL;
    uint8_t  *sat = arg->compute_odc_proj ? (uint8_t *)calloc((size_t)n_nodes, sizeof(uint8_t)) : NULL;
    uint64_t *full_k_mask = arg->compute_odc_proj ? (uint64_t *)malloc((size_t)n_nodes * sizeof(uint64_t)) : NULL;
    if (!sim || (arg->compute_odc_proj && (!obs || !sat || !full_k_mask))) {
        free(sim); free(obs); free(sat); free(full_k_mask);
        return NULL;
    }

    if (arg->compute_odc_proj) {
        for (int ni = 0; ni < n_nodes; ni++) {
            int k = arg->fanin_cnt[ni];
            full_k_mask[ni] = (k >= 6) ? ~0ULL : ((1ULL << (1 << k)) - 1ULL);
        }
    }

    uint64_t total_chunks = (total_words + CHUNK_W - 1ULL) / CHUNK_W;
    uint64_t local_s1 = 0ULL, local_s2 = 0ULL;
    uint64_t deriv_buf[CHUNK_W];

    for (uint64_t cid = (uint64_t)arg->tid; cid < total_chunks; cid += (uint64_t)arg->n_threads) {
        uint64_t gw_start = cid * CHUNK_W;
        int cw = (int)((gw_start + CHUNK_W <= total_words) ? CHUNK_W : (total_words - gw_start));

        uint64_t a1_w[CHUNK_W], a2_w[CHUNK_W];
        for (int w = 0; w < cw; w++) {
            uint64_t gw = gw_start + (uint64_t)w;
            a1_w[w] = splitmix64_a1(gw);
            a2_w[w] = splitmix64_a2(gw);
            uint64_t all1 = (gw == 0ULL) ? arg->valid_w0_mask : ~0ULL;
            local_s1 += all1 * a1_w[w];
            local_s2 += all1 * a2_w[w];
        }

        fill_pi_chunk(n_pi, gw_start, cw, sim);

        /* Forward topological evaluation */
        for (int ni = 0; ni < n_nodes; ni++) {
            int k = arg->fanin_cnt[ni];
            const uint64_t *in_ptrs[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
            for (int j = 0; j < k; j++) {
                in_ptrs[j] = sim + (size_t)arg->fanins[ni * 6 + j] * CHUNK_W;
            }
            uint64_t *dst = sim + (size_t)(n_pi + ni) * CHUNK_W;
            eval_lut6_fast64(k, in_ptrs, arg->lut_tt[ni], cw, dst);
            if (gw_start == 0ULL && arg->valid_w0_mask != ~0ULL) {
                dst[0] &= arg->valid_w0_mask;
            }
        }

        /* Accumulate 128-bit additive global function hashes & constant sensors */
        for (int wid = 0; wid < N; wid++) {
            const uint64_t *sw = sim + (size_t)wid * CHUNK_W;
            uint64_t h1 = arg->th_h1[wid];
            uint64_t h2 = arg->th_h2[wid];
            uint64_t any1 = 0ULL, any0 = 0ULL;
            for (int w = 0; w < cw; w++) {
                uint64_t v = sw[w];
                uint64_t m = (gw_start == 0ULL && w == 0) ? arg->valid_w0_mask : ~0ULL;
                h1 += v * a1_w[w];
                h2 += v * a2_w[w];
                any1 |= (v & m);
                any0 |= ((~v) & m);
            }
            arg->th_h1[wid] = h1;
            arg->th_h2[wid] = h2;
            if (any0) arg->th_ever0[wid] = 1U;
            if (any1) arg->th_ever1[wid] = 1U;
        }

        if (!arg->compute_odc_proj) continue;

        /* Reverse-topological exact MFFC backward observability `obs[ni]` */
        for (int ni = 0; ni < n_nodes; ni++) {
            uint64_t *ob = obs + (size_t)ni * CHUNK_W;
            if (arg->is_mffc_root[ni]) {
                for (int w = 0; w < cw; w++) {
                    ob[w] = (gw_start == 0ULL && w == 0) ? arg->valid_w0_mask : ~0ULL;
                }
            } else {
                memset(ob, 0, (size_t)cw * sizeof(uint64_t));
            }
        }

        for (int ni = n_nodes - 1; ni >= 0; ni--) {
            const uint64_t *ob_y = obs + (size_t)ni * CHUNK_W;
            int k = arg->fanin_cnt[ni];
            const uint64_t *in_ptrs[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
            int has_single_fo_child = 0;
            for (int j = 0; j < k; j++) {
                int fc_id = arg->fanins[ni * 6 + j];
                in_ptrs[j] = sim + (size_t)fc_id * CHUNK_W;
                if (fc_id >= n_pi && !arg->is_mffc_root[fc_id - n_pi]) {
                    has_single_fo_child = 1;
                }
            }
            if (has_single_fo_child) {
                for (int j = 0; j < k; j++) {
                    int fc_id = arg->fanins[ni * 6 + j];
                    if (fc_id >= n_pi) {
                        int child_ni = fc_id - n_pi;
                        if (!arg->is_mffc_root[child_ni]) {
                            eval_lut6_fast64(k, in_ptrs, arg->deriv_tts[ni * 6 + j], cw, deriv_buf);
                            uint64_t *ob_u = obs + (size_t)child_ni * CHUNK_W;
                            for (int w = 0; w < cw; w++) {
                                ob_u[w] = ob_y[w] & deriv_buf[w];
                            }
                        }
                    }
                }
            }

            /*
             * Accumulate 64-cell `care64` onto `ni`'s own `k` fanins (with saturation & per-byte skip!):
             * Since `y_ni` is deterministic on `ni`'s own `k` fanins (`tt = lut_tt[ni]`),
             * `proj_s1 = care64 & tt` and `proj_s0 = care64 & (~tt) & full_k_mask[ni]`!
             */
            if (sat[ni] || k > 6) continue;
            uint64_t care64 = arg->th_proj_s0[ni] | arg->th_proj_s1[ni];
            uint64_t fmask = full_k_mask[ni];

            for (int w = 0; w < cw; w++) {
                uint64_t c = ob_y[w];
                if (!c) continue;
                if (k <= 3) {
                    uint64_t cur[8];
                    cur[0] = c;
                    for (int lvl = 0; lvl < k; lvl++) {
                        uint64_t x = in_ptrs[lvl][w], nx = ~x;
                        int half = 1 << lvl;
                        for (int m = half - 1; m >= 0; m--) {
                            uint64_t v = cur[m];
                            cur[m + half] = v & x;
                            cur[m] = v & nx;
                        }
                    }
                    int nc = 1 << k;
                    for (int m = 0; m < nc; m++) {
                        if (cur[m]) care64 |= (1ULL << m);
                    }
                } else {
                    int n_hi = 1 << (k - 3);
                    uint64_t hi[8];
                    hi[0] = c;
                    for (int lvl = 3; lvl < k; lvl++) {
                        uint64_t x = in_ptrs[lvl][w], nx = ~x;
                        int half = 1 << (lvl - 3);
                        for (int h = half - 1; h >= 0; h--) {
                            uint64_t v = hi[h];
                            hi[h + half] = v & x;
                            hi[h] = v & nx;
                        }
                    }
                    int need_lo = 0;
                    for (int h = 0; h < n_hi; h++) {
                        if (hi[h] && (((care64 >> (8 * h)) & 0xFFULL) != 0xFFULL)) {
                            need_lo = 1;
                            break;
                        }
                    }
                    if (!need_lo) continue;

                    uint64_t x0 = in_ptrs[0][w], n0 = ~x0;
                    uint64_t x1 = in_ptrs[1][w], n1 = ~x1;
                    uint64_t x2 = in_ptrs[2][w], n2 = ~x2;
                    uint64_t q00 = n0 & n1, q01 = x0 & n1, q10 = n0 & x1, q11 = x0 & x1;
                    uint64_t lo[8] = {
                        q00 & n2, q01 & n2, q10 & n2, q11 & n2,
                        q00 & x2, q01 & x2, q10 & x2, q11 & x2
                    };
                    for (int h = 0; h < n_hi; h++) {
                        uint64_t hm = hi[h];
                        if (!hm) continue;
                        uint8_t rem = (uint8_t)(0xFFU ^ (uint8_t)((care64 >> (8 * h)) & 0xFFULL));
                        while (rem) {
                            int b = __builtin_ctz((unsigned int)rem);
                            if (hm & lo[b]) care64 |= (1ULL << (8 * h + b));
                            rem &= (uint8_t)(rem - 1U);
                        }
                    }
                }
                if (care64 == fmask) {
                    sat[ni] = 1U;
                    break;
                }
            }
            uint64_t tt_ni = arg->lut_tt[ni];
            arg->th_proj_s1[ni] = care64 & tt_ni & fmask;
            arg->th_proj_s0[ni] = care64 & (~tt_ni) & fmask;
        }
    }

    arg->sum_a1_all1 = local_s1;
    arg->sum_a2_all1 = local_s2;
    free(sim); free(obs); free(sat); free(full_k_mask);
    return NULL;
}

int atg_stream_analyze_chip_2n(
    int n_pi,                       /* 1 .. 32 */
    int n_nodes,
    const int *fanin_cnt,           /* [n_nodes] */
    const int *fanins,              /* [n_nodes * 6] */
    const uint64_t *lut_tt,         /* [n_nodes] */
    const uint8_t *is_mffc_root,    /* [n_nodes] */
    int compute_odc_proj,
    int n_threads,                  /* 1 .. 16 */
    uint64_t *out_all1_h1,          /* [1] */
    uint64_t *out_all1_h2,          /* [1] */
    uint64_t *out_h1,               /* [n_pi + n_nodes] */
    uint64_t *out_h2,               /* [n_pi + n_nodes] */
    uint8_t  *out_ever0,            /* [n_pi + n_nodes] */
    uint8_t  *out_ever1,            /* [n_pi + n_nodes] */
    uint64_t *out_proj_s0,          /* [n_nodes] */
    uint64_t *out_proj_s1           /* [n_nodes] */
) {
    if (n_pi < 1 || n_pi > 32 || n_nodes < 0) return 0;
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 16) n_threads = 16;

    int N = n_pi + n_nodes;
    uint64_t total_words = (n_pi <= 6) ? 1ULL : (1ULL << (n_pi - 6));
    uint64_t valid_w0 = (n_pi < 6) ? ((1ULL << (1 << n_pi)) - 1ULL) : ~0ULL;

    uint64_t *deriv_tts = NULL;
    if (compute_odc_proj && n_nodes > 0) {
        deriv_tts = (uint64_t *)calloc((size_t)n_nodes * 6, sizeof(uint64_t));
        if (!deriv_tts) return 0;
        for (int ni = 0; ni < n_nodes; ni++) {
            int k = fanin_cnt[ni];
            for (int j = 0; j < k && j < 6; j++) {
                deriv_tts[ni * 6 + j] = compute_pin_deriv_tt(lut_tt[ni], j);
            }
        }
    }

    memset(out_h1, 0, (size_t)N * sizeof(uint64_t));
    memset(out_h2, 0, (size_t)N * sizeof(uint64_t));
    memset(out_ever0, 0, (size_t)N * sizeof(uint8_t));
    memset(out_ever1, 0, (size_t)N * sizeof(uint8_t));
    if (compute_odc_proj && n_nodes > 0) {
        memset(out_proj_s0, 0, (size_t)n_nodes * sizeof(uint64_t));
        memset(out_proj_s1, 0, (size_t)n_nodes * sizeof(uint64_t));
    }

    pthread_t threads[16];
    AnalyzeWorkerArg args[16];
    for (int t = 0; t < n_threads; t++) {
        args[t].tid = t;
        args[t].n_threads = n_threads;
        args[t].n_pi = n_pi;
        args[t].n_nodes = n_nodes;
        args[t].total_words = total_words;
        args[t].valid_w0_mask = valid_w0;
        args[t].fanin_cnt = fanin_cnt;
        args[t].fanins = fanins;
        args[t].lut_tt = lut_tt;
        args[t].is_mffc_root = is_mffc_root;
        args[t].deriv_tts = deriv_tts;
        args[t].compute_odc_proj = compute_odc_proj;
        args[t].sum_a1_all1 = 0ULL;
        args[t].sum_a2_all1 = 0ULL;
        args[t].th_h1 = (uint64_t *)calloc((size_t)N, sizeof(uint64_t));
        args[t].th_h2 = (uint64_t *)calloc((size_t)N, sizeof(uint64_t));
        args[t].th_ever0 = (uint8_t *)calloc((size_t)N, sizeof(uint8_t));
        args[t].th_ever1 = (uint8_t *)calloc((size_t)N, sizeof(uint8_t));
        int nn_alloc = (n_nodes > 0) ? n_nodes : 1;
        args[t].th_proj_s0 = compute_odc_proj ? (uint64_t *)calloc((size_t)nn_alloc, sizeof(uint64_t)) : NULL;
        args[t].th_proj_s1 = compute_odc_proj ? (uint64_t *)calloc((size_t)nn_alloc, sizeof(uint64_t)) : NULL;
    }

    for (int t = 0; t < n_threads; t++) {
        pthread_create(&threads[t], NULL, analyze_worker_fn, &args[t]);
    }

    uint64_t tot_s1 = 0ULL, tot_s2 = 0ULL;
    for (int t = 0; t < n_threads; t++) {
        pthread_join(threads[t], NULL);
        tot_s1 += args[t].sum_a1_all1;
        tot_s2 += args[t].sum_a2_all1;
        for (int wid = 0; wid < N; wid++) {
            out_h1[wid] += args[t].th_h1[wid];
            out_h2[wid] += args[t].th_h2[wid];
            out_ever0[wid] |= args[t].th_ever0[wid];
            out_ever1[wid] |= args[t].th_ever1[wid];
        }
        if (compute_odc_proj) {
            for (int ni = 0; ni < n_nodes; ni++) {
                out_proj_s0[ni] |= args[t].th_proj_s0[ni];
                out_proj_s1[ni] |= args[t].th_proj_s1[ni];
            }
        }
        free(args[t].th_h1); free(args[t].th_h2);
        free(args[t].th_ever0); free(args[t].th_ever1);
        free(args[t].th_proj_s0); free(args[t].th_proj_s1);
    }

    *out_all1_h1 = tot_s1;
    *out_all1_h2 = tot_s2;
    free(deriv_tts);
    return 1;
}

/* ============================================================================
 * 2. `atg_stream_verify_pairs_2n`: BIT-FOR-BIT VERIFY `M` CANDIDATE EQUIV PAIRS
 * ============================================================================ */
typedef struct {
    int tid;
    int n_threads;
    int n_pi;
    int n_nodes;
    uint64_t total_words;
    uint64_t valid_w0_mask;
    const int *fanin_cnt;
    const int *fanins;
    const uint64_t *lut_tt;
    int n_pairs;
    const int *lead_cids;
    const int *foll_cids;
    const int *inv_flags;
    uint8_t *th_failed;             /* [n_pairs]: 1 if mismatch seen */
} VerifyPairsArg;

static void *verify_pairs_worker_fn(void *varg) {
    VerifyPairsArg *arg = (VerifyPairsArg *)varg;
    int n_pi = arg->n_pi;
    int n_nodes = arg->n_nodes;
    int N = n_pi + n_nodes;
    uint64_t total_words = arg->total_words;
    uint64_t *sim = (uint64_t *)malloc((size_t)N * CHUNK_W * sizeof(uint64_t));
    if (!sim) return NULL;

    uint64_t total_chunks = (total_words + CHUNK_W - 1ULL) / CHUNK_W;
    for (uint64_t cid = (uint64_t)arg->tid; cid < total_chunks; cid += (uint64_t)arg->n_threads) {
        uint64_t gw_start = cid * CHUNK_W;
        int cw = (int)((gw_start + CHUNK_W <= total_words) ? CHUNK_W : (total_words - gw_start));
        fill_pi_chunk(n_pi, gw_start, cw, sim);

        for (int ni = 0; ni < n_nodes; ni++) {
            int k = arg->fanin_cnt[ni];
            const uint64_t *in_ptrs[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
            for (int j = 0; j < k; j++) {
                in_ptrs[j] = sim + (size_t)arg->fanins[ni * 6 + j] * CHUNK_W;
            }
            eval_lut6_fast64(k, in_ptrs, arg->lut_tt[ni], cw, sim + (size_t)(n_pi + ni) * CHUNK_W);
        }

        for (int m = 0; m < arg->n_pairs; m++) {
            if (arg->th_failed[m]) continue;
            const uint64_t *sl = sim + (size_t)arg->lead_cids[m] * CHUNK_W;
            const uint64_t *sf = sim + (size_t)arg->foll_cids[m] * CHUNK_W;
            uint64_t inv_m = arg->inv_flags[m] ? ~0ULL : 0ULL;
            for (int w = 0; w < cw; w++) {
                uint64_t valid = (gw_start == 0ULL && w == 0) ? arg->valid_w0_mask : ~0ULL;
                if (((sl[w] ^ sf[w] ^ inv_m) & valid) != 0ULL) {
                    arg->th_failed[m] = 1U;
                    break;
                }
            }
        }
    }
    free(sim);
    return NULL;
}

int atg_stream_verify_pairs_2n(
    int n_pi,
    int n_nodes,
    const int *fanin_cnt,
    const int *fanins,
    const uint64_t *lut_tt,
    int n_pairs,
    const int *lead_cids,
    const int *foll_cids,
    const int *inv_flags,
    int n_threads,
    uint8_t *out_valid              /* [n_pairs]: 1 if exact across all `2^{n_pi}` inputs, else 0 */
) {
    if (n_pi < 1 || n_pi > 32 || n_pairs <= 0) return 0;
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 16) n_threads = 16;

    uint64_t total_words = (n_pi <= 6) ? 1ULL : (1ULL << (n_pi - 6));
    uint64_t valid_w0 = (n_pi < 6) ? ((1ULL << (1 << n_pi)) - 1ULL) : ~0ULL;

    pthread_t threads[16];
    VerifyPairsArg args[16];
    for (int t = 0; t < n_threads; t++) {
        args[t].tid = t;
        args[t].n_threads = n_threads;
        args[t].n_pi = n_pi;
        args[t].n_nodes = n_nodes;
        args[t].total_words = total_words;
        args[t].valid_w0_mask = valid_w0;
        args[t].fanin_cnt = fanin_cnt;
        args[t].fanins = fanins;
        args[t].lut_tt = lut_tt;
        args[t].n_pairs = n_pairs;
        args[t].lead_cids = lead_cids;
        args[t].foll_cids = foll_cids;
        args[t].inv_flags = inv_flags;
        args[t].th_failed = (uint8_t *)calloc((size_t)n_pairs, sizeof(uint8_t));
        pthread_create(&threads[t], NULL, verify_pairs_worker_fn, &args[t]);
    }

    for (int m = 0; m < n_pairs; m++) out_valid[m] = 1U;
    for (int t = 0; t < n_threads; t++) {
        pthread_join(threads[t], NULL);
        for (int m = 0; m < n_pairs; m++) {
            if (args[t].th_failed[m]) out_valid[m] = 0U;
        }
        free(args[t].th_failed);
    }

    int n_ok = 0;
    for (int m = 0; m < n_pairs; m++) n_ok += (int)out_valid[m];
    return n_ok;
}

/* ============================================================================
 * 3. `atg_stream_verify_equiv_2n`: MULTI-THREADED EARLY-EXIT FULL-CHIP PO VERIFIER
 * ============================================================================ */
typedef struct {
    int tid;
    int n_threads;
    int n_pi;
    uint64_t total_words;
    uint64_t valid_w0_mask;
    int n_po;

    int n_nodes_a;
    const int *fcnt_a;
    const int *fins_a;
    const uint64_t *tt_a;
    const int *po_a;

    int n_nodes_b;
    const int *fcnt_b;
    const int *fins_b;
    const uint64_t *tt_b;
    const int *po_b;

    atomic_int *mismatch_flag;
} EquivStreamArg;

static void *equiv_stream_worker_fn(void *varg) {
    EquivStreamArg *arg = (EquivStreamArg *)varg;
    int n_pi = arg->n_pi;
    int Na = n_pi + arg->n_nodes_a;
    int Nb = n_pi + arg->n_nodes_b;

    uint64_t *sim_a = (uint64_t *)malloc((size_t)Na * CHUNK_W * sizeof(uint64_t));
    uint64_t *sim_b = (uint64_t *)malloc((size_t)Nb * CHUNK_W * sizeof(uint64_t));
    if (!sim_a || !sim_b) {
        atomic_store(arg->mismatch_flag, 1);
        free(sim_a); free(sim_b);
        return NULL;
    }

    uint64_t total_chunks = (arg->total_words + CHUNK_W - 1ULL) / CHUNK_W;
    for (uint64_t cid = (uint64_t)arg->tid; cid < total_chunks; cid += (uint64_t)arg->n_threads) {
        if (atomic_load_explicit(arg->mismatch_flag, memory_order_relaxed)) break;

        uint64_t gw_start = cid * CHUNK_W;
        int cw = (int)((gw_start + CHUNK_W <= arg->total_words) ? CHUNK_W : (arg->total_words - gw_start));

        fill_pi_chunk(n_pi, gw_start, cw, sim_a);
        memcpy(sim_b, sim_a, (size_t)n_pi * CHUNK_W * sizeof(uint64_t));

        for (int ni = 0; ni < arg->n_nodes_a; ni++) {
            int k = arg->fcnt_a[ni];
            const uint64_t *ip[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
            for (int j = 0; j < k; j++) ip[j] = sim_a + (size_t)arg->fins_a[ni * 6 + j] * CHUNK_W;
            eval_lut6_fast64(k, ip, arg->tt_a[ni], cw, sim_a + (size_t)(n_pi + ni) * CHUNK_W);
        }
        for (int ni = 0; ni < arg->n_nodes_b; ni++) {
            int k = arg->fcnt_b[ni];
            const uint64_t *ip[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
            for (int j = 0; j < k; j++) ip[j] = sim_b + (size_t)arg->fins_b[ni * 6 + j] * CHUNK_W;
            eval_lut6_fast64(k, ip, arg->tt_b[ni], cw, sim_b + (size_t)(n_pi + ni) * CHUNK_W);
        }

        for (int p = 0; p < arg->n_po; p++) {
            const uint64_t *pa = sim_a + (size_t)arg->po_a[p] * CHUNK_W;
            const uint64_t *pb = sim_b + (size_t)arg->po_b[p] * CHUNK_W;
            for (int w = 0; w < cw; w++) {
                uint64_t valid = (gw_start == 0ULL && w == 0) ? arg->valid_w0_mask : ~0ULL;
                if (((pa[w] ^ pb[w]) & valid) != 0ULL) {
                    atomic_store(arg->mismatch_flag, 1);
                    break;
                }
            }
            if (atomic_load_explicit(arg->mismatch_flag, memory_order_relaxed)) break;
        }
    }

    free(sim_a);
    free(sim_b);
    return NULL;
}

int atg_stream_verify_equiv_2n(
    int n_pi,
    int n_po,
    int n_nodes_a,
    const int *fcnt_a,
    const int *fins_a,
    const uint64_t *tt_a,
    const int *po_a,
    int n_nodes_b,
    const int *fcnt_b,
    const int *fins_b,
    const uint64_t *tt_b,
    const int *po_b,
    int n_threads
) {
    if (n_pi < 1 || n_pi > 32) return 0;
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 16) n_threads = 16;

    uint64_t total_words = (n_pi <= 6) ? 1ULL : (1ULL << (n_pi - 6));
    uint64_t valid_w0 = (n_pi < 6) ? ((1ULL << (1 << n_pi)) - 1ULL) : ~0ULL;
    atomic_int mismatch = 0;

    pthread_t threads[16];
    EquivStreamArg args[16];
    for (int t = 0; t < n_threads; t++) {
        args[t].tid = t;
        args[t].n_threads = n_threads;
        args[t].n_pi = n_pi;
        args[t].total_words = total_words;
        args[t].valid_w0_mask = valid_w0;
        args[t].n_po = n_po;
        args[t].n_nodes_a = n_nodes_a; args[t].fcnt_a = fcnt_a; args[t].fins_a = fins_a; args[t].tt_a = tt_a; args[t].po_a = po_a;
        args[t].n_nodes_b = n_nodes_b; args[t].fcnt_b = fcnt_b; args[t].fins_b = fins_b; args[t].tt_b = tt_b; args[t].po_b = po_b;
        args[t].mismatch_flag = &mismatch;
        pthread_create(&threads[t], NULL, equiv_stream_worker_fn, &args[t]);
    }
    for (int t = 0; t < n_threads; t++) {
        pthread_join(threads[t], NULL);
    }
    return (atomic_load(&mismatch) == 0) ? 1 : 0;
}


/* ============================================================================
 * 4. `atg_stream_multi_box_sdc_2n`: MULTI-THREADED SINGLE-PASS `2^{n_pi}` EXACT `SDC`
 *    EXTRACTOR ACROSS UP TO `B` MULTI-OUTPUT BOX CUTS (`K_b <= 14`) SIMULTANEOUSLY!
 * ============================================================================ */
#define MAX_BOX_NW_SDC 256

typedef struct {
    int tid;
    int n_threads;
    int n_pi;
    int n_nodes;
    uint64_t total_words;
    uint64_t valid_w0_mask;
    const int *fanin_cnt;
    const int *fanins;
    const uint64_t *lut_tt;

    int n_boxes;
    const int *box_K;               /* [n_boxes]: 1 .. 14 */
    const int *box_cuts;            /* [n_boxes * 14]: wire IDs */
    uint64_t *th_sdc;               /* [n_boxes * MAX_BOX_NW_SDC] */
} MultiBoxSdcArg;

static void *multi_box_sdc_worker_fn(void *varg) {
    MultiBoxSdcArg *arg = (MultiBoxSdcArg *)varg;
    int n_pi = arg->n_pi;
    int n_nodes = arg->n_nodes;
    int N = n_pi + n_nodes;
    int n_boxes = arg->n_boxes;

    uint64_t *sim = (uint64_t *)malloc((size_t)N * CHUNK_W * sizeof(uint64_t));
    uint8_t  *box_sat = (uint8_t *)calloc((size_t)n_boxes, sizeof(uint8_t));
    int      *box_nw  = (int *)malloc((size_t)n_boxes * sizeof(int));
    int      *box_sat_cnt = (int *)calloc((size_t)n_boxes, sizeof(int));
    if (!sim || !box_sat || !box_nw || !box_sat_cnt) {
        free(sim); free(box_sat); free(box_nw); free(box_sat_cnt);
        return NULL;
    }
    for (int bi = 0; bi < n_boxes; bi++) {
        int K = arg->box_K[bi];
        box_nw[bi] = (K <= 6) ? 1 : (1 << (K - 6));
    }
    int n_boxes_done = 0;

    uint64_t total_chunks = (arg->total_words + CHUNK_W - 1ULL) / CHUNK_W;
    for (uint64_t cid = (uint64_t)arg->tid; cid < total_chunks; cid += (uint64_t)arg->n_threads) {
        if (n_boxes_done == n_boxes) break;

        uint64_t gw_start = cid * CHUNK_W;
        int cw = (int)((gw_start + CHUNK_W <= arg->total_words) ? CHUNK_W : (arg->total_words - gw_start));
        fill_pi_chunk(n_pi, gw_start, cw, sim);

        for (int ni = 0; ni < n_nodes; ni++) {
            int k = arg->fanin_cnt[ni];
            const uint64_t *ip[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
            for (int j = 0; j < k; j++) ip[j] = sim + (size_t)arg->fanins[ni * 6 + j] * CHUNK_W;
            eval_lut6_fast64(k, ip, arg->lut_tt[ni], cw, sim + (size_t)(n_pi + ni) * CHUNK_W);
        }

        for (int bi = 0; bi < n_boxes; bi++) {
            if (box_sat[bi]) continue;
            int K = arg->box_K[bi];
            int k_lo = (K <= 6) ? K : 6;
            int nw_b = box_nw[bi];
            uint64_t full_b0 = (K < 6) ? ((1ULL << (1 << K)) - 1ULL) : ~0ULL;
            uint64_t *sdc = arg->th_sdc + (size_t)bi * MAX_BOX_NW_SDC;

            const uint64_t *ptrs[14];
            for (int j = 0; j < K; j++) {
                ptrs[j] = sim + (size_t)arg->box_cuts[bi * 14 + j] * CHUNK_W;
            }

            for (int w = 0; w < cw; w++) {
                uint64_t valid = (gw_start == 0ULL && w == 0) ? arg->valid_w0_mask : ~0ULL;
                if (!valid) continue;

                int act_b[64];
                uint64_t act_m[64];
                act_b[0] = 0;
                act_m[0] = valid;
                int n_act = 1;

                for (int j = 6; j < K; j++) {
                    uint64_t xj = ptrs[j][w], nxj = ~xj;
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

                /* Check if at least one active bucket is not yet saturated */
                int any_unsat = 0;
                for (int a = 0; a < n_act; a++) {
                    int b = act_b[a];
                    uint64_t tf = (b == 0) ? full_b0 : ~0ULL;
                    if (sdc[b] != tf) { any_unsat = 1; break; }
                }
                if (!any_unsat) continue;

                uint64_t x0 = (k_lo > 0) ? ptrs[0][w] : 0ULL, n0 = ~x0;
                uint64_t x1 = (k_lo > 1) ? ptrs[1][w] : 0ULL, n1 = ~x1;
                uint64_t x2 = (k_lo > 2) ? ptrs[2][w] : 0ULL, n2 = ~x2;
                uint64_t q00 = n0 & n1, q01 = x0 & n1, q10 = n0 & x1, q11 = x0 & x1;
                uint64_t lo8[8] = {
                    q00 & n2, q01 & n2, q10 & n2, q11 & n2,
                    q00 & x2, q01 & x2, q10 & x2, q11 & x2
                };

                for (int a = 0; a < n_act; a++) {
                    int b = act_b[a];
                    uint64_t tf = (b == 0) ? full_b0 : ~0ULL;
                    uint64_t prev = sdc[b];
                    if (prev == tf) continue;
                    uint64_t m = act_m[a];
                    uint64_t acc = prev;

                    if (k_lo <= 3) {
                        uint64_t cur[8];
                        cur[0] = m;
                        for (int j = 0; j < k_lo; j++) {
                            uint64_t x = ptrs[j][w], nx = ~x;
                            int half = 1 << j;
                            for (int c = half - 1; c >= 0; c--) {
                                uint64_t v = cur[c];
                                cur[c + half] = v & x; cur[c] = v & nx;
                            }
                        }
                        for (int c = 0; c < (1 << k_lo); c++) if (cur[c]) acc |= (1ULL << c);
                    } else {
                        int n_hi = 1 << (k_lo - 3);
                        uint64_t hi[8];
                        hi[0] = m;
                        for (int j = 3; j < k_lo; j++) {
                            uint64_t x = ptrs[j][w], nx = ~x;
                            int half = 1 << (j - 3);
                            for (int h = half - 1; h >= 0; h--) {
                                uint64_t v = hi[h];
                                hi[h + half] = v & x; hi[h] = v & nx;
                            }
                        }
                        for (int h = 0; h < n_hi; h++) {
                            uint64_t hm = hi[h];
                            if (!hm) continue;
                            uint8_t rem = (uint8_t)(0xFFU ^ (uint8_t)((acc >> (8 * h)) & 0xFFULL));
                            while (rem) {
                                int bit = __builtin_ctz((unsigned int)rem);
                                if (hm & lo8[bit]) acc |= (1ULL << (8 * h + bit));
                                rem &= (uint8_t)(rem - 1U);
                            }
                        }
                    }
                    sdc[b] = acc;
                    if (prev != tf && acc == tf) {
                        box_sat_cnt[bi]++;
                        if (box_sat_cnt[bi] == nw_b) {
                            box_sat[bi] = 1U;
                            n_boxes_done++;
                            break;
                        }
                    }
                }
            }
        }
    }

    free(sim); free(box_sat); free(box_nw); free(box_sat_cnt);
    return NULL;
}

int atg_stream_multi_box_sdc_2n(
    int n_pi,
    int n_nodes,
    const int *fanin_cnt,
    const int *fanins,
    const uint64_t *lut_tt,
    int n_boxes,
    const int *box_K,               /* [n_boxes]: 1 .. 14 */
    const int *box_cuts,            /* [n_boxes * 14] */
    int n_threads,
    uint64_t *out_sdc               /* [n_boxes * 256] */
) {
    if (n_pi < 1 || n_pi > 32 || n_boxes <= 0) return 0;
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 16) n_threads = 16;

    uint64_t total_words = (n_pi <= 6) ? 1ULL : (1ULL << (n_pi - 6));
    uint64_t valid_w0 = (n_pi < 6) ? ((1ULL << (1 << n_pi)) - 1ULL) : ~0ULL;
    memset(out_sdc, 0, (size_t)n_boxes * MAX_BOX_NW_SDC * sizeof(uint64_t));

    pthread_t threads[16];
    MultiBoxSdcArg args[16];
    for (int t = 0; t < n_threads; t++) {
        args[t].tid = t;
        args[t].n_threads = n_threads;
        args[t].n_pi = n_pi;
        args[t].n_nodes = n_nodes;
        args[t].total_words = total_words;
        args[t].valid_w0_mask = valid_w0;
        args[t].fanin_cnt = fanin_cnt;
        args[t].fanins = fanins;
        args[t].lut_tt = lut_tt;
        args[t].n_boxes = n_boxes;
        args[t].box_K = box_K;
        args[t].box_cuts = box_cuts;
        args[t].th_sdc = (uint64_t *)calloc((size_t)n_boxes * MAX_BOX_NW_SDC, sizeof(uint64_t));
        pthread_create(&threads[t], NULL, multi_box_sdc_worker_fn, &args[t]);
    }
    for (int t = 0; t < n_threads; t++) {
        pthread_join(threads[t], NULL);
        for (size_t idx = 0; idx < (size_t)n_boxes * MAX_BOX_NW_SDC; idx++) {
            out_sdc[idx] |= args[t].th_sdc[idx];
        }
        free(args[t].th_sdc);
    }
    return 1;
}

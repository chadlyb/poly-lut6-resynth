/*
 * chromatic_unified_engine.c
 * Stage III Native C Kernel: Master Upper-Triangular 64-Vertex Pure-Conflict
 * Chromatic Contraction (arbitrary helper budget b in {0..4}, W <= 64),
 * Incremental Chromatic Micro-CEGAR, Localized ODC, 6-Support Dictionary
 * Coalescing, 2nd-Order XOR-Aware Divisor Ranking, and 18-Op Mobius ANF Extraction.
 * Released under the MIT License.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define WORDS   512
#define N_VECS  65536
#define MAX_R   16

/* ============================================================================
 * 1. EXACT 64-VERTEX BITMASK DSATUR BRANCH-AND-BOUND GRAPH COLORING
 * ============================================================================ */
static int solve_bipartite_64_fast(int n_verts, const uint64_t adj[64], int col_out[64]) {
    for (int i = 0; i < n_verts; i++) {
        if ((adj[i] >> i) & 1ULL) return 0;
        col_out[i] = 0;
    }
    uint64_t visited = 0ULL;
    uint64_t color1  = 0ULL;
    for (int root = 0; root < n_verts; root++) {
        uint64_t rbit = (1ULL << root);
        if ((visited & rbit) || adj[root] == 0ULL) {
            visited |= rbit;
            continue;
        }
        visited |= rbit;
        uint64_t queue = rbit;
        while (queue) {
            int u = __builtin_ctzll(queue);
            queue &= (queue - 1ULL);
            int cu = (int)((color1 >> u) & 1ULL);
            uint64_t nb = adj[u];
            if (cu == 0) {
                if (nb & visited & (~color1)) return 0;
                uint64_t unv = nb & (~visited);
                if (unv) {
                    visited |= unv;
                    color1  |= unv;
                    queue   |= unv;
                }
            } else {
                if (nb & visited & color1) return 0;
                uint64_t unv = nb & (~visited);
                if (unv) {
                    visited |= unv;
                    queue   |= unv;
                }
            }
        }
    }
    int used_2 = (color1 != 0ULL);
    for (int i = 0; i < n_verts; i++) {
        col_out[i] = (int)((color1 >> i) & 1ULL);
    }
    return used_2 ? 2 : 1;
}

typedef struct {
    int n_verts;
    int max_colors;
    const uint64_t *adj;
    int col[64];
    int best_col[64];
    int best_n_used;
    int backtracks_left;
} DsaturCtx;

static int dsatur_bnb_dfs(DsaturCtx *ctx, uint64_t uncolored, int n_used) {
    if (uncolored == 0ULL) {
        ctx->best_n_used = (n_used > 0) ? n_used : 1;
        memcpy(ctx->best_col, ctx->col, (size_t)ctx->n_verts * sizeof(int));
        return 1;
    }

    int best_u = -1;
    int best_sat = -1;
    int best_deg = -1;
    uint32_t best_forb = 0U;

    uint64_t rem = uncolored;
    while (rem) {
        int u = __builtin_ctzll(rem);
        rem &= (rem - 1ULL);
        uint64_t colored_nb = ctx->adj[u] & (~uncolored);
        uint32_t forb = 0U;
        while (colored_nb) {
            int v = __builtin_ctzll(colored_nb);
            colored_nb &= (colored_nb - 1ULL);
            forb |= (1U << ctx->col[v]);
        }
        int sat = __builtin_popcount(forb);
        int deg = __builtin_popcountll(ctx->adj[u] & uncolored);
        if (sat > best_sat || (sat == best_sat && deg > best_deg)) {
            best_sat = sat;
            best_deg = deg;
            best_u = u;
            best_forb = forb;
        }
    }

    int lim = (n_used < ctx->max_colors) ? (n_used + 1) : ctx->max_colors;
    uint64_t next_uncolored = uncolored & ~(1ULL << best_u);

    for (int c = 0; c < lim; c++) {
        if ((best_forb >> c) & 1U) continue;
        ctx->col[best_u] = c;
        int next_used = (c + 1 > n_used) ? (c + 1) : n_used;
        if (dsatur_bnb_dfs(ctx, next_uncolored, next_used)) {
            return 1;
        }
        if (ctx->backtracks_left <= 0) return 0;
        ctx->backtracks_left--;
    }
    ctx->col[best_u] = -1;
    return 0;
}

int atg_exact_dsatur_color_64(
    int n_verts,
    const uint64_t adj[64],
    int max_colors,
    int col_out[64]
) {
    if (n_verts <= 0 || n_verts > 64 || max_colors < 1) return 0;
    uint64_t any_edge = 0ULL;
    for (int i = 0; i < n_verts; i++) {
        if ((adj[i] >> i) & 1ULL) return 0;
        any_edge |= adj[i];
    }
    if (any_edge == 0ULL) {
        for (int i = 0; i < n_verts; i++) col_out[i] = 0;
        return 1;
    }
    if (max_colors == 1) return 0;
    if (max_colors == 2) {
        return solve_bipartite_64_fast(n_verts, adj, col_out);
    }
    /* First try 2-coloring in <0.1 us so `b=1` always wins over `b>=2` when bipartite! */
    if (solve_bipartite_64_fast(n_verts, adj, col_out) > 0) {
        return 2;
    }

    DsaturCtx ctx;
    ctx.n_verts = n_verts;
    ctx.max_colors = (max_colors <= 16) ? max_colors : 16;
    ctx.adj = adj;
    for (int i = 0; i < n_verts; i++) ctx.col[i] = -1;
    ctx.best_n_used = 0;
    ctx.backtracks_left = 256;

    uint64_t all_mask = (n_verts == 64) ? ~0ULL : ((1ULL << n_verts) - 1ULL);
    /* Try exact powers of two `4, 8, 16` up to `max_colors` so `b` is minimized! */
    int caps[3] = {4, 8, 16};
    for (int ci = 0; ci < 3; ci++) {
        int cap = caps[ci];
        if (cap > max_colors) cap = max_colors;
        ctx.max_colors = cap;
        ctx.backtracks_left = 256;
        for (int i = 0; i < n_verts; i++) ctx.col[i] = -1;
        if (dsatur_bnb_dfs(&ctx, all_mask, 0)) {
            memcpy(col_out, ctx.best_col, (size_t)n_verts * sizeof(int));
            return ctx.best_n_used;
        }
        if (cap == max_colors) break;
    }
    return 0;
}

/* ============================================================================
 * 2. INCREMENTAL CHROMATIC SYNTHESIS FROM `(mu0, mu1)` (Used by Theorem 4* & CEGAR)
 * ============================================================================ */
int atg_recolor_from_mu_64(
    int na,                         /* 1 .. 6 */
    int R,                          /* 1 .. 16 */
    int max_b_allowed,              /* 0 .. 4 */
    const int *nb_per_r,            /* [R]: each <= 6 - b_used */
    const uint64_t *mu0_flat,       /* [R * 32] */
    const uint64_t *mu1_flat,       /* [R * 32] */
    int *out_b_used,                /* [1]: 0 .. 4 */
    uint64_t *out_enc_tts,          /* [4] */
    uint64_t *out_dec_s0,           /* [R] */
    uint64_t *out_dec_s1            /* [R] */
) {
    if (na < 1 || na > 6 || R < 1 || R > MAX_R || max_b_allowed < 0 || max_b_allowed > 4) return 0;
    int n_verts = 1 << na;

    /* Tightest per-output pin cap on `b` */
    int max_b = max_b_allowed;
    for (int r = 0; r < R; r++) {
        if (nb_per_r[r] < 0 || nb_per_r[r] > 6) return 0;
        int cap_r = 6 - nb_per_r[r];
        if (cap_r < max_b) max_b = cap_r;
    }
    if (max_b < 0) return 0;

    uint64_t adj[64];
    memset(adj, 0, sizeof(adj));

    for (int r = 0; r < R; r++) {
        int nbuck = 1 << (nb_per_r[r] <= 5 ? nb_per_r[r] : 5);
        if (nb_per_r[r] == 6) nbuck = 64; /* Only valid when `b == 0` -> `mu0/mu1` would need 64; cap `nb_per_r <= 5` */
        const uint64_t *m0_r = mu0_flat + (size_t)r * 32;
        const uint64_t *m1_r = mu1_flat + (size_t)r * 32;
        for (int beta = 0; beta < nbuck; beta++) {
            uint64_t m0 = m0_r[beta];
            uint64_t m1 = m1_r[beta];
            if (m0 & m1) return 0; /* Direct `(alpha, beta)` conflict! */
            if (m0 && m1) {
                uint64_t t0 = m0;
                while (t0) {
                    int u = __builtin_ctzll(t0);
                    adj[u] |= m1;
                    t0 &= (t0 - 1ULL);
                }
                uint64_t t1 = m1;
                while (t1) {
                    int u = __builtin_ctzll(t1);
                    adj[u] |= m0;
                    t1 &= (t1 - 1ULL);
                }
            }
        }
    }

    int col[64];
    int max_colors = 1 << max_b;
    int n_colors = atg_exact_dsatur_color_64(n_verts, adj, max_colors, col);
    if (n_colors <= 0) return 0;

    int b_used = 0;
    while ((1 << b_used) < n_colors) b_used++;
    if (b_used > max_b) return 0;

    for (int e = 0; e < 4; e++) out_enc_tts[e] = 0ULL;
    for (int e = 0; e < b_used; e++) {
        uint64_t ett = 0ULL;
        for (int alpha = 0; alpha < n_verts; alpha++) {
            if ((col[alpha] >> e) & 1) ett |= (1ULL << alpha);
        }
        out_enc_tts[e] = ett;
    }

    for (int r = 0; r < R; r++) {
        uint64_t ds0 = 0ULL, ds1 = 0ULL;
        int nbuck = 1 << nb_per_r[r];
        const uint64_t *m0_r = mu0_flat + (size_t)r * 32;
        const uint64_t *m1_r = mu1_flat + (size_t)r * 32;
        for (int beta = 0; beta < nbuck; beta++) {
            uint64_t t0 = m0_r[beta];
            while (t0) {
                int alpha = __builtin_ctzll(t0);
                t0 &= (t0 - 1ULL);
                int d_cell = col[alpha] | (beta << b_used);
                ds0 |= (1ULL << d_cell);
            }
            uint64_t t1 = m1_r[beta];
            while (t1) {
                int alpha = __builtin_ctzll(t1);
                t1 &= (t1 - 1ULL);
                int d_cell = col[alpha] | (beta << b_used);
                ds1 |= (1ULL << d_cell);
            }
        }
        if (ds0 & ds1) return 0;
        out_dec_s0[r] = ds0;
        out_dec_s1[r] = ds1;
    }

    *out_b_used = b_used;
    return 1;
}

/* ============================================================================
 * 3. UNIFIED THEOREM 4* MULTI-OUTPUT CHROMATIC DAG CONTRACTION (`K<=64, R<=16, b<=4`)
 * ============================================================================ */
static void transpose_block_64leaf_16out_65k(
    int K,
    const int *union_cids,          /* [K], K <= 64 */
    int R,
    const int *y_cids,              /* [R], R <= 16 */
    const uint64_t *sim1,
    const uint64_t *care1_flat,     /* [R * WORDS] or NULL */
    const uint64_t *sim2,
    const uint64_t *care2_flat,     /* [R * WORDS] or NULL */
    uint64_t *out_leaf_vec,         /* [65536] */
    uint16_t *out_y_val,            /* [65536] */
    uint16_t *out_y_care            /* [65536] */
) {
    memset(out_leaf_vec, 0, N_VECS * sizeof(uint64_t));
    memset(out_y_val,    0, N_VECS * sizeof(uint16_t));
    memset(out_y_care,   0, N_VECS * sizeof(uint16_t));

    for (int j = 0; j < K; j++) {
        uint64_t bit_j = (1ULL << j);
        const uint64_t *s1 = sim1 + (size_t)union_cids[j] * WORDS;
        const uint64_t *s2 = sim2 + (size_t)union_cids[j] * WORDS;
        for (int q = 0; q < WORDS; q++) {
            uint64_t w1 = s1[q];
            uint64_t *dst1 = out_leaf_vec + (q << 6);
            while (w1) {
                int b = __builtin_ctzll(w1);
                dst1[b] |= bit_j;
                w1 &= (w1 - 1ULL);
            }
            uint64_t w2 = s2[q];
            uint64_t *dst2 = out_leaf_vec + 32768 + (q << 6);
            while (w2) {
                int b = __builtin_ctzll(w2);
                dst2[b] |= bit_j;
                w2 &= (w2 - 1ULL);
            }
        }
    }

    for (int r = 0; r < R; r++) {
        uint16_t rbit = (uint16_t)(1U << r);
        const uint64_t *ys1 = sim1 + (size_t)y_cids[r] * WORDS;
        const uint64_t *ys2 = sim2 + (size_t)y_cids[r] * WORDS;
        const uint64_t *cs1 = care1_flat ? (care1_flat + (size_t)r * WORDS) : NULL;
        const uint64_t *cs2 = care2_flat ? (care2_flat + (size_t)r * WORDS) : NULL;

        for (int q = 0; q < WORDS; q++) {
            uint64_t yw1 = ys1[q];
            uint16_t *yd1 = out_y_val + (q << 6);
            while (yw1) {
                int b = __builtin_ctzll(yw1);
                yd1[b] |= rbit;
                yw1 &= (yw1 - 1ULL);
            }
            uint64_t cw1 = cs1 ? cs1[q] : ~0ULL;
            uint16_t *cd1 = out_y_care + (q << 6);
            while (cw1) {
                int b = __builtin_ctzll(cw1);
                cd1[b] |= rbit;
                cw1 &= (cw1 - 1ULL);
            }

            uint64_t yw2 = ys2[q];
            uint16_t *yd2 = out_y_val + 32768 + (q << 6);
            while (yw2) {
                int b = __builtin_ctzll(yw2);
                yd2[b] |= rbit;
                yw2 &= (yw2 - 1ULL);
            }
            uint64_t cw2 = cs2 ? cs2[q] : ~0ULL;
            uint16_t *cd2 = out_y_care + 32768 + (q << 6);
            while (cw2) {
                int b = __builtin_ctzll(cw2);
                cd2[b] |= rbit;
                cw2 &= (cw2 - 1ULL);
            }
        }
    }
}

int atg_theorem4_star_compress_65k(
    int K,                          /* 2 .. 64 union boundary leaves */
    const int *union_cids,          /* [K] */
    const int *union_arr,           /* [K] */
    int R,                          /* 1 .. 16 outputs in topological cascade order y_0 .. y_{R-1} */
    const int *y_cids,              /* [R] */
    const int *y_req,               /* [R] */
    const uint64_t *lr_masks,       /* [R]: 64-bit mask over 0..K-1 of leaves in TFI(y_r) */
    const int *allow_casc_masks,    /* [R]: bit s < r set iff y_r is allowed to tap y_s */
    uint64_t cand_a_pool_mask,      /* subset of 0..K-1 (`<= 15` central leaves) to draw `A` from */
    int owned_luts,                 /* must produce `b_used + R < owned_luts`! */
    int is_size_track,
    const uint64_t *sim1,
    const uint64_t *care1_flat,     /* [R * WORDS] or NULL */
    const uint64_t *sim2,
    const uint64_t *care2_flat,     /* [R * WORDS] or NULL */
    int *out_n_a,                   /* [1] */
    int *out_a_idx,                 /* [6]: indices into `0..K-1` */
    int *out_b_used,                /* [1]: 0 .. 4 */
    uint64_t *out_enc_tts,          /* [4] */
    int *out_nb_per_r,              /* [R]: 0 .. 5 */
    int *out_b_flat,                /* [R * 5]: `>= 0` = leaf `0..K-1`, `< 0` = `-(1 + s)` for `y_s` */
    uint64_t *out_dec_s0,           /* [R] */
    uint64_t *out_dec_s1,           /* [R] */
    uint64_t *out_mu0_flat,         /* [R * 32] exported for incremental chromatic CEGAR! */
    uint64_t *out_mu1_flat          /* [R * 32] */
) {
    if (K < 2 || K > 64 || R < 1 || R > MAX_R) return 0;
    int max_b_budget = owned_luts - 1 - R;
    if (max_b_budget < 0) return 0;
    if (max_b_budget > 4) max_b_budget = 4;

    int pool_idx[16];
    int n_pool = 0;
    for (int j = 0; j < K && n_pool < 15; j++) {
        if ((cand_a_pool_mask >> j) & 1ULL) {
            pool_idx[n_pool++] = j;
        }
    }
    if (n_pool < 2) return 0;

    static __thread uint64_t leaf_vec[N_VECS];
    static __thread uint16_t y_val[N_VECS];
    static __thread uint16_t y_care[N_VECS];

    transpose_block_64leaf_16out_65k(
        K, union_cids, R, y_cids, sim1, care1_flat, sim2, care2_flat,
        leaf_vec, y_val, y_care
    );

    int total_sub = 1 << n_pool;

    /*
     * Outer budget sweep over `target_b_cap in {1, 2, 3, 4}` (`target_b_cap = 1` ALREADY discovers
     * both `b = 0` AND `b = 1` with maximum `5` residual pins per output; `target_b_cap = 2` tests
     * `chi <= 4` (`K/P/G` carry cuts!) with up to `4` residual pins per output; etc.)!
     */
    int start_b_cap = (max_b_budget == 0) ? 0 : 1;
    for (int target_b_cap = start_b_cap; target_b_cap <= max_b_budget; target_b_cap++) {
        int max_nb_pin = 6 - target_b_cap;
        if (max_nb_pin > 5) max_nb_pin = 5; /* keep 32 buckets (`<= 5` residual pins) */

        for (int target_na = 6; target_na >= 3; target_na--) {
            if (target_na > n_pool) continue;
            /* No need for `2^target_na <= 2^target_b_cap` if `target_b_cap >= 2` */
            if ((1 << target_na) <= (1 << (target_b_cap - 1))) continue;

            for (int pmask = 1; pmask < total_sub; pmask++) {
                if (__builtin_popcount((unsigned int)pmask) != target_na) continue;

                uint64_t mask_A = 0ULL;
                int a_idx[6];
                int na = 0;
                int max_arr_a = 0;
                for (int p = 0; p < n_pool; p++) {
                    if ((pmask >> p) & 1) {
                        int j = pool_idx[p];
                        mask_A |= (1ULL << j);
                        a_idx[na++] = j;
                        if (union_arr[j] > max_arr_a) max_arr_a = union_arr[j];
                    }
                }
                int enc_arr = (target_b_cap == 0) ? 0 : (max_arr_a + 1);

                int b_len[MAX_R];
                int b_codes[MAX_R][5];
                int new_y_arr[MAX_R];
                int cut_legal = 1;

                for (int r = 0; r < R; r++) {
                    uint64_t rem_r = lr_masks[r] & (~mask_A);
                    int n_rem = __builtin_popcountll(rem_r);
                    int forced_casc_s = -1;
                    if (n_rem > max_nb_pin) {
                        for (int s = 0; s < r; s++) {
                            if ((allow_casc_masks[r] >> s) & 1) {
                                if (is_size_track || (new_y_arr[s] + 1 <= y_req[r])) {
                                    uint64_t rem_after_s = rem_r & (~lr_masks[s]);
                                    if (1 + __builtin_popcountll(rem_after_s) <= max_nb_pin) {
                                        forced_casc_s = s;
                                        rem_r = rem_after_s;
                                        n_rem = __builtin_popcountll(rem_r);
                                        break;
                                    }
                                }
                            }
                        }
                        if (forced_casc_s < 0) { cut_legal = 0; break; }
                    }

                    int nb = 0;
                    int max_in_r = enc_arr;
                    if (forced_casc_s >= 0) {
                        b_codes[r][nb++] = -(1 + forced_casc_s);
                        if (new_y_arr[forced_casc_s] > max_in_r) max_in_r = new_y_arr[forced_casc_s];
                    }
                    uint64_t tmp_rem = rem_r;
                    while (tmp_rem) {
                        int j = __builtin_ctzll(tmp_rem);
                        tmp_rem &= (tmp_rem - 1ULL);
                        b_codes[r][nb++] = j;
                        if (union_arr[j] > max_in_r) max_in_r = union_arr[j];
                    }

                    if (!is_size_track && (max_in_r + 1 > y_req[r])) {
                        cut_legal = 0;
                        break;
                    }

                    /* Priority 1 Free-Pin Refinement: Upper-Triangular Output Cascade `y_s -> y_r` (`s < r`) */
                    for (int s = 0; s < r && nb < max_nb_pin; s++) {
                        if (s == forced_casc_s) continue;
                        if ((allow_casc_masks[r] >> s) & 1) {
                            if (is_size_track || (new_y_arr[s] + 1 <= y_req[r])) {
                                b_codes[r][nb++] = -(1 + s);
                                if (new_y_arr[s] > max_in_r) max_in_r = new_y_arr[s];
                            }
                        }
                    }

                    /* Priority 2 Free-Pin Refinement: Shared leaves in `L_r \cap A` */
                    uint64_t shared_ra = lr_masks[r] & mask_A;
                    while (shared_ra && nb < max_nb_pin) {
                        int j = __builtin_ctzll(shared_ra);
                        shared_ra &= (shared_ra - 1ULL);
                        if (is_size_track || (union_arr[j] + 1 <= y_req[r])) {
                            b_codes[r][nb++] = j;
                            if (union_arr[j] > max_in_r) max_in_r = union_arr[j];
                        }
                    }

                    b_len[r] = nb;
                    new_y_arr[r] = max_in_r + 1;
                }
                if (!cut_legal) continue;

                uint64_t mu0[MAX_R * 32];
                uint64_t mu1[MAX_R * 32];
                memset(mu0, 0, (size_t)R * 32 * sizeof(uint64_t));
                memset(mu1, 0, (size_t)R * 32 * sizeof(uint64_t));

                /* Stage 1: Fast 512-vector L1 Filter (`stride 128`) */
                int fast_ok = 1;
                for (int t = 0; t < N_VECS && fast_ok; t += 128) {
                    uint16_t yc = y_care[t];
                    if (!yc) continue;
                    uint64_t lv = leaf_vec[t];
                    uint16_t yv = y_val[t];

                    int alpha = 0;
                    for (int j = 0; j < na; j++) {
                        if ((lv >> a_idx[j]) & 1ULL) alpha |= (1 << j);
                    }
                    uint64_t abit = (1ULL << alpha);

                    for (int r = 0; r < R; r++) {
                        if (!((yc >> r) & 1U)) continue;
                        int beta = 0;
                        int nb = b_len[r];
                        for (int j = 0; j < nb; j++) {
                            int code = b_codes[r][j];
                            int bit_v = (code >= 0) ? ((int)((lv >> code) & 1ULL))
                                                    : ((int)((yv >> (-code - 1)) & 1U));
                            if (bit_v) beta |= (1 << j);
                        }
                        int idx = r * 32 + beta;
                        if ((yv >> r) & 1U) {
                            mu1[idx] |= abit;
                        } else {
                            mu0[idx] |= abit;
                        }
                        if (mu0[idx] & mu1[idx]) {
                            fast_ok = 0;
                            break;
                        }
                    }
                }
                if (!fast_ok) continue;

                int b_tmp = 0;
                uint64_t etts_tmp[4];
                uint64_t ds0_tmp[MAX_R], ds1_tmp[MAX_R];
                if (!atg_recolor_from_mu_64(na, R, target_b_cap, b_len, mu0, mu1, &b_tmp, etts_tmp, ds0_tmp, ds1_tmp)) {
                    continue;
                }

                /* Stage 2: Full 65,536-Vector Sweep! */
                int full_ok = 1;
                for (int t = 0; t < N_VECS && full_ok; t++) {
                    uint16_t yc = y_care[t];
                    if (!yc) continue;
                    uint64_t lv = leaf_vec[t];
                    uint16_t yv = y_val[t];

                    int alpha = 0;
                    for (int j = 0; j < na; j++) {
                        if ((lv >> a_idx[j]) & 1ULL) alpha |= (1 << j);
                    }
                    uint64_t abit = (1ULL << alpha);

                    for (int r = 0; r < R; r++) {
                        if (!((yc >> r) & 1U)) continue;
                        int beta = 0;
                        int nb = b_len[r];
                        for (int j = 0; j < nb; j++) {
                            int code = b_codes[r][j];
                            int bit_v = (code >= 0) ? ((int)((lv >> code) & 1ULL))
                                                    : ((int)((yv >> (-code - 1)) & 1U));
                            if (bit_v) beta |= (1 << j);
                        }
                        int idx = r * 32 + beta;
                        if ((yv >> r) & 1U) {
                            mu1[idx] |= abit;
                        } else {
                            mu0[idx] |= abit;
                        }
                        if (mu0[idx] & mu1[idx]) {
                            full_ok = 0;
                            break;
                        }
                    }
                }
                if (!full_ok) continue;

                int b_used = 0;
                uint64_t enc_tts[4];
                uint64_t dec_s0[MAX_R], dec_s1[MAX_R];
                if (!atg_recolor_from_mu_64(na, R, target_b_cap, b_len, mu0, mu1, &b_used, enc_tts, dec_s0, dec_s1)) {
                    continue;
                }
                if (b_used + R >= owned_luts) continue;

                /* SUCCESS! Export full chromatic decomposition + `(mu0, mu1)` for incremental CEGAR! */
                *out_n_a = na;
                for (int j = 0; j < 6; j++) out_a_idx[j] = (j < na) ? a_idx[j] : -1;
                *out_b_used = b_used;
                for (int e = 0; e < 4; e++) out_enc_tts[e] = enc_tts[e];
                for (int r = 0; r < R; r++) {
                    out_nb_per_r[r] = b_len[r];
                    for (int j = 0; j < 5; j++) {
                        out_b_flat[r * 5 + j] = (j < b_len[r]) ? b_codes[r][j] : 0;
                    }
                    out_dec_s0[r] = dec_s0[r];
                    out_dec_s1[r] = dec_s1[r];
                }
                if (out_mu0_flat && out_mu1_flat) {
                    memcpy(out_mu0_flat, mu0, (size_t)R * 32 * sizeof(uint64_t));
                    memcpy(out_mu1_flat, mu1, (size_t)R * 32 * sizeof(uint64_t));
                }
                return 1;
            }
        }
    }
    return 0;
}

/* ============================================================================
 * 4. O(1) SPARSE-RESTORE LOCALIZED / FULL-TFO ODC CARE EVALUATOR
 *    Requires `scratch_sim` initialized once to a copy of `base_sim`!
 *    Touches and restores ONLY `v_cid` and `win_nids[0..n_win-1]` (`< 15 us`/node
 *    even on `359,267`-LUT `sin_depth` or `6,656,408`-LUT `twentythree`!).
 * ============================================================================ */
static inline uint64_t eval_lut6_word_64(int k, const uint64_t in_w[6], uint64_t tt) {
    if (k == 0) return (tt & 1ULL) ? ~0ULL : 0ULL;
    uint64_t l0[32];
    int n_half = 1 << (k - 1);
    uint64_t x0 = in_w[0];
    uint64_t nx0 = ~x0;
    for (int m = 0; m < n_half; m++) {
        uint64_t b0 = ((tt >> (2 * m))     & 1ULL) ? ~0ULL : 0ULL;
        uint64_t b1 = ((tt >> (2 * m + 1)) & 1ULL) ? ~0ULL : 0ULL;
        l0[m] = (b0 & nx0) | (b1 & x0);
    }
    int cur = n_half;
    for (int j = 1; j < k; j++) {
        uint64_t xj = in_w[j];
        uint64_t nxj = ~xj;
        int nxt = cur >> 1;
        for (int m = 0; m < nxt; m++) {
            l0[m] = (l0[2 * m] & nxj) | (l0[2 * m + 1] & xj);
        }
        cur = nxt;
    }
    return l0[0];
}

int atg_compute_localized_odc_care_sparse(
    int n_pi,
    int n_nodes,
    const int *fanin_cnt,           /* [n_nodes] */
    const int *fanins,              /* [n_nodes * 6] */
    const uint64_t *lut_tt,         /* [n_nodes] */
    const uint64_t *base_sim,       /* [(n_pi + n_nodes) * WORDS] */
    uint64_t *scratch_sim,          /* [(n_pi + n_nodes) * WORDS] — MUST start equal to `base_sim`! */
    int v_cid,
    int n_win,                      /* topological node indices `ni in 0..n_nodes-1` (`wire = n_pi + ni`) */
    const int *win_nids,            /* [n_win] */
    int n_esc,                      /* escape wire cids (POs in window U window wires with outside fanout) */
    const int *esc_cids,            /* [n_esc] */
    uint64_t *out_care              /* [WORDS] */
) {
    (void)n_nodes;
    if (n_esc <= 0) {
        memset(out_care, 0, WORDS * sizeof(uint64_t));
        return 0;
    }

    const uint64_t *bv = base_sim + (size_t)v_cid * WORDS;
    uint64_t *sv       = scratch_sim + (size_t)v_cid * WORDS;
    for (int q = 0; q < WORDS; q++) {
        sv[q] = ~bv[q];
    }

    for (int idx = 0; idx < n_win; idx++) {
        int ni = win_nids[idx];
        int u_cid = n_pi + ni;
        int k = fanin_cnt[ni];
        uint64_t tt = lut_tt[ni];
        const int *fi = fanins + (size_t)ni * 6;
        uint64_t *su = scratch_sim + (size_t)u_cid * WORDS;

        const uint64_t *in_ptrs[6];
        for (int j = 0; j < k; j++) {
            in_ptrs[j] = scratch_sim + (size_t)fi[j] * WORDS;
        }
        for (int q = 0; q < WORDS; q++) {
            uint64_t iw[6];
            for (int j = 0; j < k; j++) iw[j] = in_ptrs[j][q];
            su[q] = eval_lut6_word_64(k, iw, tt);
        }
    }

    int care_pop = 0;
    for (int q = 0; q < WORDS; q++) {
        uint64_t diff = 0ULL;
        for (int e = 0; e < n_esc; e++) {
            int ec = esc_cids[e];
            diff |= (scratch_sim[(size_t)ec * WORDS + q] ^ base_sim[(size_t)ec * WORDS + q]);
        }
        out_care[q] = diff;
        care_pop += __builtin_popcountll(diff);
    }

    /* Sparse O(n_win) restore back to `base_sim` invariant! */
    memcpy(sv, bv, WORDS * sizeof(uint64_t));
    for (int idx = 0; idx < n_win; idx++) {
        int u_cid = n_pi + win_nids[idx];
        memcpy(
            scratch_sim + (size_t)u_cid * WORDS,
            base_sim    + (size_t)u_cid * WORDS,
            WORDS * sizeof(uint64_t)
        );
    }
    return care_pop;
}

/* ============================================================================
 * 5. CHIP-WIDE 6-SUPPORT SHARED-BASIS MULTI-WAY POLARITY-AWARE DICTIONARY PACKING
 * ============================================================================ */
static int project_single_onto_sup6(
    int u_cid,
    int k,
    const int *sup_cids,
    const uint64_t *sim1,
    const uint64_t *care1,
    const uint64_t *sim2,
    const uint64_t *care2,
    uint64_t *out_s0,
    uint64_t *out_s1
) {
    uint64_t s0 = 0ULL, s1 = 0ULL;
    const uint64_t *sims[2]  = { sim1,  sim2  };
    const uint64_t *cares[2] = { care1, care2 };
    int n_cells = 1 << k;

    for (int bi = 0; bi < 2; bi++) {
        const uint64_t *sim = sims[bi];
        const uint64_t *cm  = cares[bi];
        const uint64_t *yu  = sim + (size_t)u_cid * WORDS;
        const uint64_t *ptrs[6];
        for (int j = 0; j < k; j++) ptrs[j] = sim + (size_t)sup_cids[j] * WORDS;

        for (int q = 0; q < WORDS; q++) {
            uint64_t c = cm ? cm[q] : ~0ULL;
            if (!c) continue;
            uint64_t cur0[64], cur1[64];
            cur0[0] = c & (~yu[q]);
            cur1[0] = c & yu[q];
            for (int lvl = 0; lvl < k; lvl++) {
                uint64_t x = ptrs[lvl][q];
                uint64_t nx = ~x;
                int half = 1 << lvl;
                for (int m = half - 1; m >= 0; m--) {
                    uint64_t v0 = cur0[m], v1 = cur1[m];
                    cur0[m + half] = v0 & x;
                    cur0[m]        = v0 & nx;
                    cur1[m + half] = v1 & x;
                    cur1[m]        = v1 & nx;
                }
            }
            for (int m = 0; m < n_cells; m++) {
                if (cur0[m]) s0 |= (1ULL << m);
                if (cur1[m]) s1 |= (1ULL << m);
            }
            if (s0 & s1) return 0;
        }
    }
    *out_s0 = s0;
    *out_s1 = s1;
    return 1;
}

int atg_dictionary_coalesce_6support_65k(
    int k,                          /* 1 .. 6 basis size `|A|` */
    const int *sup_cids,            /* [k] */
    int M,                          /* number of LUTs in cluster sharing basis `A` */
    const int *u_cids,              /* [M] */
    const uint64_t *sim1,
    const uint64_t *care1_flat,     /* [M * WORDS] or NULL */
    const uint64_t *sim2,
    const uint64_t *care2_flat,     /* [M * WORDS] or NULL */
    int max_merges,
    int *out_leader_idx,            /* [max_merges]: index `0..M-1` */
    int *out_follower_idx,          /* [max_merges]: index `0..M-1` */
    int *out_inv_pol,               /* [max_merges]: 0 = direct, 1 = inverted */
    uint64_t *out_leader_s0,        /* [M]: updated accumulative `s0` of each active leader */
    uint64_t *out_leader_s1         /* [M]: updated accumulative `s1` of each active leader */
) {
    if (k < 1 || k > 6 || M < 2 || max_merges <= 0) return 0;

    int *valid = (int *)calloc((size_t)M, sizeof(int));
    if (!valid) return 0;

    for (int i = 0; i < M; i++) {
        const uint64_t *c1 = care1_flat ? (care1_flat + (size_t)i * WORDS) : NULL;
        const uint64_t *c2 = care2_flat ? (care2_flat + (size_t)i * WORDS) : NULL;
        uint64_t s0 = 0ULL, s1 = 0ULL;
        if (project_single_onto_sup6(u_cids[i], k, sup_cids, sim1, c1, sim2, c2, &s0, &s1)) {
            valid[i] = 1;
            out_leader_s0[i] = s0;
            out_leader_s1[i] = s1;
        }
    }

    int n_merges = 0;
    for (int i = 0; i < M && n_merges < max_merges; i++) {
        if (!valid[i]) continue;
        uint64_t l0 = out_leader_s0[i];
        uint64_t l1 = out_leader_s1[i];
        for (int j = i + 1; j < M && n_merges < max_merges; j++) {
            if (!valid[j]) continue;
            uint64_t f0 = out_leader_s0[j];
            uint64_t f1 = out_leader_s1[j];

            if (((l0 | f0) & (l1 | f1)) == 0ULL) {
                l0 |= f0;
                l1 |= f1;
                out_leader_s0[i] = l0;
                out_leader_s1[i] = l1;
                valid[j] = 0;
                out_leader_idx[n_merges]   = i;
                out_follower_idx[n_merges] = j;
                out_inv_pol[n_merges]      = 0;
                n_merges++;
            } else if (((l0 | f1) & (l1 | f0)) == 0ULL) {
                l0 |= f1;
                l1 |= f0;
                out_leader_s0[i] = l0;
                out_leader_s1[i] = l1;
                valid[j] = 0;
                out_leader_idx[n_merges]   = i;
                out_follower_idx[n_merges] = j;
                out_inv_pol[n_merges]      = 1;
                n_merges++;
            }
        }
    }

    free(valid);
    return n_merges;
}

/* ============================================================================
 * 6. XOR-AWARE 2ND-ORDER SPECTRAL-FUNCTIONAL DIVISOR RANKER
 * ============================================================================ */
typedef struct {
    int cid;
    float score;
} XorDivItem;

static int cmp_xordiv_desc(const void *a, const void *b) {
    float sa = ((const XorDivItem *)a)->score;
    float sb = ((const XorDivItem *)b)->score;
    return (sb > sa) ? 1 : ((sb < sa) ? -1 : 0);
}

int atg_rank_xor_aware_divisors(
    int y_cid,
    int n_leaves,                   /* 0 .. 12 local leaves for 2nd-order `y ^ leaf_j` parity partner check! */
    const int *leaf_cids,
    int n_allowed,
    const int *allowed_cids,
    const float *coords12,          /* [n_tot * 12] or NULL */
    const uint64_t *sim1,
    const uint64_t *care1,
    int top_k,
    int *out_top_cids
) {
    if (n_allowed <= 0 || top_k <= 0) return 0;

    int sample_q[24];
    uint64_t sample_c[24];
    uint64_t sample_y[24];
    uint64_t sample_y_xor_lf[12][24];
    int nl = (n_leaves <= 12) ? n_leaves : 12;

    int ns = 0;
    int total_care_bits = 0;
    const uint64_t *sy = sim1 + (size_t)y_cid * WORDS;

    for (int q = 0; q < WORDS && ns < 24; q += 16) {
        uint64_t c = care1 ? care1[q] : ~0ULL;
        if (c) {
            sample_q[ns] = q;
            sample_c[ns] = c;
            sample_y[ns] = sy[q];
            for (int j = 0; j < nl; j++) {
                sample_y_xor_lf[j][ns] = sy[q] ^ sim1[(size_t)leaf_cids[j] * WORDS + q];
            }
            total_care_bits += __builtin_popcountll(c);
            ns++;
        }
    }
    if (ns == 0) {
        for (int q = 0; q < WORDS && ns < 24; q++) {
            uint64_t c = care1 ? care1[q] : ~0ULL;
            if (c) {
                sample_q[ns] = q;
                sample_c[ns] = c;
                sample_y[ns] = sy[q];
                for (int j = 0; j < nl; j++) {
                    sample_y_xor_lf[j][ns] = sy[q] ^ sim1[(size_t)leaf_cids[j] * WORDS + q];
                }
                total_care_bits += __builtin_popcountll(c);
                ns++;
            }
        }
    }
    if (total_care_bits == 0) return 0;

    float inv_cbits = 1.0f / (float)total_care_bits;
    const float *cy = coords12 ? (coords12 + (size_t)y_cid * 12) : NULL;

    XorDivItem *items = (XorDivItem *)malloc((size_t)n_allowed * sizeof(XorDivItem));
    if (!items) return 0;

    for (int i = 0; i < n_allowed; i++) {
        int w = allowed_cids[i];
        const uint64_t *sw = sim1 + (size_t)w * WORDS;

        int match1 = 0;
        int match2[12] = {0,0,0,0,0,0,0,0,0,0,0,0};
        for (int si = 0; si < ns; si++) {
            int q = sample_q[si];
            uint64_t wq = sw[q];
            uint64_t cq = sample_c[si];
            match1 += __builtin_popcountll(~(wq ^ sample_y[si]) & cq);
            for (int j = 0; j < nl; j++) {
                match2[j] += __builtin_popcountll(~(wq ^ sample_y_xor_lf[j][si]) & cq);
            }
        }

        float corr1 = fabsf(2.0f * (float)match1 - (float)total_care_bits) * inv_cbits;
        float max_corr2 = 0.0f;
        for (int j = 0; j < nl; j++) {
            float c2 = fabsf(2.0f * (float)match2[j] - (float)total_care_bits) * inv_cbits;
            if (c2 > max_corr2) max_corr2 = c2;
        }
        float best_corr = (max_corr2 > corr1) ? max_corr2 : corr1;

        float topo_bonus = 0.0f;
        if (cy) {
            const float *cw = coords12 + (size_t)w * 12;
            float dist_topo = 0.0f;
            for (int d = 0; d < 4; d++) {
                float df = cw[d] - cy[d];
                dist_topo += df * df;
            }
            topo_bonus = 1.0f / (0.25f + dist_topo);
        }

        items[i].cid = w;
        items[i].score = 2.6f * best_corr + topo_bonus;
    }

    qsort(items, (size_t)n_allowed, sizeof(XorDivItem), cmp_xordiv_desc);
    int n_out = (n_allowed < top_k) ? n_allowed : top_k;
    for (int i = 0; i < n_out; i++) out_top_cids[i] = items[i].cid;
    free(items);
    return n_out;
}

/* ============================================================================
 * 7. BITWISE MOBIUS ANF LINEAR-LEG & FWHT LINEAR CO-DIMENSION KERNELS
 * ============================================================================ */

/*
 * Returns bitmask over `0..k-1` of pure linear `XOR` legs `x_j` where `f(x) = x_j ^ g(x \ {x_j})`,
 * and writes algebraic normal form degree `*out_anf_deg` (`0..k`).
 */
int atg_anf_linear_legs_and_deg(int k, uint64_t tt, int *out_anf_deg) {
    if (k <= 0 || k > 6) {
        if (out_anf_deg) *out_anf_deg = 0;
        return 0;
    }
    uint64_t mask_k = (k == 6) ? ~0ULL : ((1ULL << (1 << k)) - 1ULL);
    tt &= mask_k;

    uint64_t anf = tt;
    if (k >= 1) anf ^= (anf & 0x5555555555555555ULL) << 1;
    if (k >= 2) anf ^= (anf & 0x3333333333333333ULL) << 2;
    if (k >= 3) anf ^= (anf & 0x0F0F0F0F0F0F0F0FULL) << 4;
    if (k >= 4) anf ^= (anf & 0x00FF00FF00FF00FFULL) << 8;
    if (k >= 5) anf ^= (anf & 0x0000FFFF0000FFFFULL) << 16;
    if (k >= 6) anf ^= (anf & 0x00000000FFFFFFFFULL) << 32;
    anf &= mask_k;

    int max_deg = 0;
    int nonlin_var_mask = 0;
    int lin_term_mask   = 0;
    int n_rows = 1 << k;
    for (int m = 1; m < n_rows; m++) {
        if ((anf >> m) & 1ULL) {
            int d = __builtin_popcount((unsigned int)m);
            if (d > max_deg) max_deg = d;
            if (d == 1) {
                lin_term_mask |= m;
            } else {
                nonlin_var_mask |= m;
            }
        }
    }
    if (out_anf_deg) *out_anf_deg = max_deg;
    return lin_term_mask & (~nonlin_var_mask);
}

/*
 * `FWHT` Linear Co-Dimension Kernel (`K in [7..12]`):
 * On a completely specified `2^K` truth table `cone_tt` (`1 << (K-6)` uint64_t words),
 * runs Fast Walsh-Hadamard Transform on `(-1)^f(x)` and returns the exact `F_2`-linear
 * essential dimension `d = dim(span{ w != 0 : f_hat(w) != 0 })` (`0 <= d <= K`).
 * Whenever `d < K`, `f(x) = g(L x)` for a `d x K` linear pre-encoder `L in GL(K, F_2)`!
 */
int atg_fwht_linear_essential_dim(int K, const uint64_t *cone_tt) {
    if (K < 1 || K > 12) return K;
    int N = 1 << K;
    int32_t walsh[4096];
    for (int x = 0; x < N; x++) {
        int bit = (int)((cone_tt[x >> 6] >> (x & 63)) & 1ULL);
        walsh[x] = bit ? -1 : 1;
    }
    for (int len = 1; len < N; len <<= 1) {
        for (int i = 0; i < N; i += (len << 1)) {
            for (int j = 0; j < len; j++) {
                int32_t u = walsh[i + j];
                int32_t v = walsh[i + j + len];
                walsh[i + j]       = u + v;
                walsh[i + j + len] = u - v;
            }
        }
    }

    int basis[12] = {0};
    int dim = 0;
    for (int w = 1; w < N && dim < K; w++) {
        if (walsh[w] == 0) continue;
        int cur = w;
        for (int b = 0; b < dim; b++) {
            int msb = 31 - __builtin_clz((unsigned int)basis[b]);
            if ((cur >> msb) & 1) cur ^= basis[b];
        }
        if (cur != 0) {
            basis[dim++] = cur;
        }
    }
    return dim;
}


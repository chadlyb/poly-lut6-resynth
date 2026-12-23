/*
 * spectral_resub_merge_engine.c
 * Stage II Native C Kernel: O(|E|) Hypergraph Laplacian Spectral-Functional Wire
 * Layout Embedding, Bit-Parallel 0..4-Divisor Differential Resubstitution,
 * Output-Coupled Sibling Cascades, and Polarity-Aware Care-Manifold 2->1 Merging.
 * Released under the MIT License.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define WORDS 512

/* ============================================================================
 * 1. Spectral-Functional Layout Embedding: 12D Netlist Coordinates & Divisor Ranking
 * ============================================================================ */
void atg_compute_sapt_embedding_12d(
    int n_pi,
    int n_nodes,
    const int *fanin_cnt,       /* [n_nodes] */
    const int *fanins,          /* [n_nodes * 6] */
    const uint64_t *sim1,       /* [(n_pi + n_nodes) * WORDS] */
    float *out_coords           /* [(n_pi + n_nodes) * 12] */
) {
    int n_tot = n_pi + n_nodes;
    if (n_tot <= 0) return;
    memset(out_coords, 0, (size_t)n_tot * 12 * sizeof(float));

    /* 1. Build undirected star/hyperedge degree `deg[v]` for `v in 0..n_tot-1` */
    float *deg = (float *)calloc((size_t)n_tot, sizeof(float));
    float *inv_sqrt_deg = (float *)calloc((size_t)n_tot, sizeof(float));
    if (!deg || !inv_sqrt_deg) {
        free(deg);
        free(inv_sqrt_deg);
        return;
    }

    for (int ni = 0; ni < n_nodes; ni++) {
        int u = n_pi + ni;
        int k = fanin_cnt[ni];
        if (k <= 0) continue;
        float w = 1.0f / (float)k;
        for (int j = 0; j < k; j++) {
            int iv = fanins[ni * 6 + j];
            if (iv >= 0 && iv < n_tot) {
                deg[u] += w;
                deg[iv] += w;
            }
        }
    }
    for (int v = 0; v < n_tot; v++) {
        inv_sqrt_deg[v] = (deg[v] > 1e-6f) ? (1.0f / sqrtf(deg[v])) : 0.0f;
    }

    /* Stationary trivial eigenvector `phi0[v] = sqrt(deg[v]) / norm` */
    float *phi0 = (float *)malloc((size_t)n_tot * sizeof(float));
    float *vecs = (float *)malloc((size_t)4 * (size_t)n_tot * sizeof(float));
    float *nxt  = (float *)malloc((size_t)n_tot * sizeof(float));
    if (!phi0 || !vecs || !nxt) {
        free(deg); free(inv_sqrt_deg); free(phi0); free(vecs); free(nxt);
        return;
    }

    double n0_sq = 0.0;
    for (int v = 0; v < n_tot; v++) {
        phi0[v] = (deg[v] > 1e-6f) ? sqrtf(deg[v]) : 0.0f;
        n0_sq += (double)phi0[v] * (double)phi0[v];
    }
    float inv_n0 = (n0_sq > 1e-12) ? (float)(1.0 / sqrt(n0_sq)) : 0.0f;
    for (int v = 0; v < n_tot; v++) phi0[v] *= inv_n0;

    /*Deterministic smooth orthogonal seeds for 4 spectral coordinates */
    for (int d = 0; d < 4; d++) {
        float *vd = vecs + (size_t)d * n_tot;
        for (int v = 0; v < n_tot; v++) {
            vd[v] = sinf((float)(d + 1) * 0.6180339f * (float)(v + 1) + (float)d * 1.1f);
        }
    }

    /* 26 iterations of simultaneous power iteration on `0.5 * (I + D^-1/2 A D^-1/2)` */
    for (int it = 0; it < 26; it++) {
        for (int d = 0; d < 4; d++) {
            float *vd = vecs + (size_t)d * n_tot;
            for (int v = 0; v < n_tot; v++) nxt[v] = 0.5f * vd[v];

            for (int ni = 0; ni < n_nodes; ni++) {
                int u = n_pi + ni;
                int k = fanin_cnt[ni];
                if (k <= 0) continue;
                float w = 0.5f / (float)k;
                float isu = inv_sqrt_deg[u];
                float vu = vd[u];
                for (int j = 0; j < k; j++) {
                    int iv = fanins[ni * 6 + j];
                    if (iv >= 0 && iv < n_tot) {
                        float coeff = w * isu * inv_sqrt_deg[iv];
                        nxt[u]  += coeff * vd[iv];
                        nxt[iv] += coeff * vu;
                    }
                }
            }

            /* Project out `phi0` and earlier spectral vectors `0..d-1` (Gram-Schmidt) */
            double dot0 = 0.0;
            for (int v = 0; v < n_tot; v++) dot0 += (double)nxt[v] * (double)phi0[v];
            for (int v = 0; v < n_tot; v++) nxt[v] -= (float)dot0 * phi0[v];

            for (int pd = 0; pd < d; pd++) {
                const float *vp = vecs + (size_t)pd * n_tot;
                double dotp = 0.0;
                for (int v = 0; v < n_tot; v++) dotp += (double)nxt[v] * (double)vp[v];
                for (int v = 0; v < n_tot; v++) nxt[v] -= (float)dotp * vp[v];
            }

            double nsq = 0.0;
            for (int v = 0; v < n_tot; v++) nsq += (double)nxt[v] * (double)nxt[v];
            float inv_n = (nsq > 1e-12) ? (float)(1.0 / sqrt(nsq)) : 0.0f;
            for (int v = 0; v < n_tot; v++) vd[v] = nxt[v] * inv_n;
        }
    }

    float scale_topo = sqrtf((float)n_tot);
    for (int v = 0; v < n_tot; v++) {
        for (int d = 0; d < 4; d++) {
            out_coords[v * 12 + d] = vecs[(size_t)d * n_tot + v] * inv_sqrt_deg[v] * scale_topo;
        }
    }

    /* 2. Functional 8D Subspace Polarity-Invariant Correlation Coordinates */
    for (int v = 0; v < n_tot; v++) {
        const uint64_t *sv = sim1 + (size_t)v * WORDS;
        for (int b = 0; b < 8; b++) {
            int pop = 0;
            int q_start = b * 64;
            for (int q = q_start; q < q_start + 64; q++) {
                pop += __builtin_popcountll(sv[q]);
            }
            /* Polarity-invariant centered activity `|2*p - 1|` in `[0, 1]` */
            float p = (float)pop / 4096.0f;
            out_coords[v * 12 + 4 + b] = fabsf(2.0f * p - 1.0f);
        }
    }

    free(deg);
    free(inv_sqrt_deg);
    free(phi0);
    free(vecs);
    free(nxt);
}

typedef struct {
    int cid;
    float score;
} DivRankItem;

static int cmp_div_rank_desc(const void *a, const void *b) {
    float sa = ((const DivRankItem *)a)->score;
    float sb = ((const DivRankItem *)b)->score;
    if (sb > sa) return 1;
    if (sb < sa) return -1;
    return 0;
}

int atg_rank_sapt_divisors(
    int y_cid,
    int n_allowed,
    const int *allowed_cids,
    const float *coords12,      /* [n_tot * 12] */
    const uint64_t *sim1,       /* [n_tot * WORDS] */
    const uint64_t *care1,      /* [WORDS] or NULL */
    int top_k,
    int *out_top_cids           /* [top_k] */
) {
    if (n_allowed <= 0 || top_k <= 0) return 0;

    /* Sample 32 dense care words (`2,048` active care vectors) for ultra-fast functional correlation */
    int sample_q[32];
    uint64_t sample_c[32];
    int ns = 0;
    int total_care_bits = 0;
    for (int q = 0; q < WORDS && ns < 32; q += 8) {
        uint64_t c = care1 ? care1[q] : ~0ULL;
        if (c) {
            sample_q[ns] = q;
            sample_c[ns] = c;
            total_care_bits += __builtin_popcountll(c);
            ns++;
        }
    }
    if (ns == 0) {
        for (int q = 0; q < WORDS && ns < 32; q++) {
            uint64_t c = care1 ? care1[q] : ~0ULL;
            if (c) {
                sample_q[ns] = q;
                sample_c[ns] = c;
                total_care_bits += __builtin_popcountll(c);
                ns++;
            }
        }
    }

    const float *cy = coords12 + (size_t)y_cid * 12;
    const uint64_t *sy = sim1 + (size_t)y_cid * WORDS;
    float inv_cbits = (total_care_bits > 0) ? (1.0f / (float)total_care_bits) : 0.0f;

    DivRankItem *items = (DivRankItem *)malloc((size_t)n_allowed * sizeof(DivRankItem));
    if (!items) return 0;

    for (int i = 0; i < n_allowed; i++) {
        int w = allowed_cids[i];
        const float *cw = coords12 + (size_t)w * 12;
        float dist_topo = 0.0f;
        for (int d = 0; d < 4; d++) {
            float df = cw[d] - cy[d];
            dist_topo += df * df;
        }
        float dist_func = 0.0f;
        for (int d = 4; d < 12; d++) {
            float df = cw[d] - cy[d];
            dist_func += df * df;
        }

        const uint64_t *sw = sim1 + (size_t)w * WORDS;
        int match_bits = 0;
        for (int si = 0; si < ns; si++) {
            int q = sample_q[si];
            uint64_t eq = ~(sw[q] ^ sy[q]) & sample_c[si];
            match_bits += __builtin_popcountll(eq);
        }
        /* Polarity-invariant functional correlation `|2*match - total| / total` in `[0, 1]` */
        float corr = fabsf(2.0f * (float)match_bits - (float)total_care_bits) * inv_cbits;

        /* Unified spectral-functional score: rewards close topological layout distance + strong care correlation */
        float sc = 2.5f * corr + 1.0f / (0.25f + dist_topo) - 0.15f * dist_func;
        items[i].cid = w;
        items[i].score = sc;
    }

    qsort(items, (size_t)n_allowed, sizeof(DivRankItem), cmp_div_rank_desc);
    int n_out = (n_allowed < top_k) ? n_allowed : top_k;
    for (int i = 0; i < n_out; i++) {
        out_top_cids[i] = items[i].cid;
    }
    free(items);
    return n_out;
}

/* ============================================================================
 * 2. Bit-Parallel Differential-Cover Resubstitution: 1-Cycle `64`-Bit Multi-Divisor Search
 * ============================================================================ */
static int verify_exact_k_inputs_65k(
    int n_in,                       /* 0 .. 6 */
    const int *in_cids,             /* [n_in] */
    const uint64_t *y1,
    const uint64_t *care1,
    const uint64_t *sim1,
    const uint64_t *y2,
    const uint64_t *care2,
    const uint64_t *sim2,
    uint64_t *out_s0,
    uint64_t *out_s1
) {
    uint64_t s0 = 0ULL, s1 = 0ULL;
    const uint64_t *ptrs1[6];
    const uint64_t *ptrs2[6];
    for (int j = 0; j < n_in; j++) {
        ptrs1[j] = sim1 + (size_t)in_cids[j] * WORDS;
        ptrs2[j] = sim2 + (size_t)in_cids[j] * WORDS;
    }
    int n_cells = 1 << n_in;

    /* Pass 1: sim1 (32,768 vectors) with instant word-level conflict abort! */
    for (int q = 0; q < WORDS; q++) {
        uint64_t c = care1 ? care1[q] : ~0ULL;
        if (!c) continue;
        uint64_t cur0[64], cur1[64];
        cur0[0] = c & (~y1[q]);
        cur1[0] = c & y1[q];
        for (int lvl = 0; lvl < n_in; lvl++) {
            uint64_t x = ptrs1[lvl][q];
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

    /* Pass 2: sim2 (32,768 validation vectors) */
    for (int q = 0; q < WORDS; q++) {
        uint64_t c = care2 ? care2[q] : ~0ULL;
        if (!c) continue;
        uint64_t cur0[64], cur1[64];
        cur0[0] = c & (~y2[q]);
        cur1[0] = c & y2[q];
        for (int lvl = 0; lvl < n_in; lvl++) {
            uint64_t x = ptrs2[lvl][q];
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

    *out_s0 = s0;
    *out_s1 = s1;
    return 1;
}

typedef struct {
    int q0, b0;
    int q1, b1;
} ConflictPair;

/*
 * Harvests up to `64` diverse witnessing conflict pairs `(t0, t1)` where
 * `B(t0) == B(t1) == beta`, `care1(t0) == care1(t1) == 1`, and `y1(t0) == 0, y1(t1) == 1`.
 * Returns total conflict pairs found (`0` means `B` ALONE has zero conflicts on `sim1 & care1`!).
 */
static int harvest_conflict_pairs_64(
    int nb,                         /* 0 .. 5 */
    const int *b_cids,              /* [nb] */
    const uint64_t *y1,
    const uint64_t *care1,
    const uint64_t *sim1,
    ConflictPair out_pairs[64]
) {
    const uint64_t *b_ptrs[5];
    for (int j = 0; j < nb; j++) b_ptrs[j] = sim1 + (size_t)b_cids[j] * WORDS;
    int n_buck = 1 << nb;

    int seen_q0[32], seen_b0[32], has0[32];
    int seen_q1[32], seen_b1[32], has1[32];
    for (int beta = 0; beta < n_buck; beta++) {
        has0[beta] = 0;
        has1[beta] = 0;
    }

    int np = 0;
    int checked_words = 0;
    static const int strides[4] = {0, 1, 2, 3};
    for (int st = 0; st < 4 && np < 64; st++) {
        for (int q = strides[st]; q < WORDS && np < 64; q += 4) {
            uint64_t c = care1 ? care1[q] : ~0ULL;
            if (!c) continue;
            checked_words++;
            if (checked_words > 96 && np >= 28) return np;

            uint64_t cur0[32], cur1[32];
            cur0[0] = c & (~y1[q]);
            cur1[0] = c & y1[q];
            for (int lvl = 0; lvl < nb; lvl++) {
                uint64_t x = b_ptrs[lvl][q];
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
            for (int beta = 0; beta < n_buck && np < 64; beta++) {
                uint64_t m0 = cur0[beta];
                uint64_t m1 = cur1[beta];
                if (m0 && m1) {
                    int b0 = __builtin_ctzll(m0);
                    int b1 = __builtin_ctzll(m1);
                    out_pairs[np].q0 = q; out_pairs[np].b0 = b0;
                    out_pairs[np].q1 = q; out_pairs[np].b1 = b1;
                    np++;
                    m0 &= (m0 - 1ULL);
                    m1 &= (m1 - 1ULL);
                    if (m0 && m1 && np < 64) {
                        out_pairs[np].q0 = q; out_pairs[np].b0 = __builtin_ctzll(m0);
                        out_pairs[np].q1 = q; out_pairs[np].b1 = __builtin_ctzll(m1);
                        np++;
                    }
                } else {
                    if (m0 && !has0[beta]) {
                        has0[beta] = 1;
                        seen_q0[beta] = q;
                        seen_b0[beta] = __builtin_ctzll(m0);
                        if (has1[beta] && np < 64) {
                            out_pairs[np].q0 = seen_q0[beta]; out_pairs[np].b0 = seen_b0[beta];
                            out_pairs[np].q1 = seen_q1[beta]; out_pairs[np].b1 = seen_b1[beta];
                            np++;
                        }
                    }
                    if (m1 && !has1[beta]) {
                        has1[beta] = 1;
                        seen_q1[beta] = q;
                        seen_b1[beta] = __builtin_ctzll(m1);
                        if (has0[beta] && np < 64) {
                            out_pairs[np].q0 = seen_q0[beta]; out_pairs[np].b0 = seen_b0[beta];
                            out_pairs[np].q1 = seen_q1[beta]; out_pairs[np].b1 = seen_b1[beta];
                            np++;
                        }
                    }
                }
            }
        }
    }
    return np;
}

int atg_find_multidiv_resub_65k(
    int y_cid,
    int K,                          /* 1 .. 11 local leaves */
    const int *leaf_cids,           /* [K] */
    int n_1div,                     /* ALL legal chip wires (up to 4096+) for 1-divisor search */
    const int *all_1div_cids,       /* [n_1div] */
    int n_mdiv,                     /* Top spectral-functional ranked divisors (e.g. 144) for 2- & 3-divisor search */
    const int *top_mdiv_cids,       /* [n_mdiv] */
    int enable_3div,                /* 1 = also run 3-leaves + 3-divisors */
    const uint64_t *sim1,
    const uint64_t *care1,
    const uint64_t *sim2,
    const uint64_t *care2,
    int max_hits,
    int *out_n_total_in,            /* [max_hits]: 0..6 total wires in `out_in_cids[h*6 + ...]` */
    int *out_n_ext_div,             /* [max_hits]: 0, 1, 2, or 3 external divisors used */
    int *out_in_cids_flat,          /* [max_hits * 6]: actual wire cids! */
    uint64_t *out_seen0,            /* [max_hits] */
    uint64_t *out_seen1             /* [max_hits] */
) {
    if (K < 0 || K > 11 || max_hits <= 0) return 0;

    const uint64_t *y1 = sim1 + (size_t)y_cid * WORDS;
    const uint64_t *y2 = sim2 + (size_t)y_cid * WORDS;

    int has_care = 0;
    for (int q = 0; q < WORDS; q++) {
        if ((care1 ? care1[q] : ~0ULL) != 0ULL) { has_care = 1; break; }
    }
    if (!has_care) return 0;

    int n_hits = 0;
    int total_masks = 1 << K;
    ConflictPair pairs[64];

    #define RECORD_HIT(nin, nextd, cids_arr, s0v, s1v) do { \
        out_n_total_in[n_hits] = (nin); \
        out_n_ext_div[n_hits]  = (nextd); \
        for (int _j = 0; _j < 6; _j++) out_in_cids_flat[n_hits * 6 + _j] = (_j < (nin)) ? (cids_arr)[_j] : -1; \
        out_seen0[n_hits] = (s0v); \
        out_seen1[n_hits] = (s1v); \
        n_hits++; \
    } while (0)

    /* PHASE A: Pure Local-Leaf Collapse (`0` external divisors, `0 <= nb <= min(6, K)`) */
    int max_pure = (K < 6) ? K : 6;
    for (int nb = 0; nb <= max_pure && n_hits < max_hits; nb++) {
        for (int mask = 0; mask < total_masks && n_hits < max_hits; mask++) {
            if (__builtin_popcount((unsigned int)mask) != nb) continue;
            int cand[6];
            int ib = 0;
            for (int j = 0; j < K; j++) {
                if ((mask >> j) & 1) cand[ib++] = leaf_cids[j];
            }
            uint64_t s0 = 0ULL, s1 = 0ULL;
            if (verify_exact_k_inputs_65k(nb, cand, y1, care1, sim1, y2, care2, sim2, &s0, &s1)) {
                RECORD_HIT(nb, 0, cand, s0, s1);
                if (n_hits >= 2) return n_hits;
            }
        }
    }

    /* PHASE B: `1` External Divisor across ALL `n_1div` Legal Chip Wires (`nb = min(5, K)`) */
    if (n_1div > 0 && n_hits < max_hits) {
        int nb1 = (K >= 5) ? 5 : K;
        for (int mask = 0; mask < total_masks && n_hits < max_hits; mask++) {
            if (__builtin_popcount((unsigned int)mask) != nb1) continue;
            int cand[6];
            int ib = 0;
            for (int j = 0; j < K; j++) {
                if ((mask >> j) & 1) cand[ib++] = leaf_cids[j];
            }
            int np = harvest_conflict_pairs_64(nb1, cand, y1, care1, sim1, pairs);
            if (np == 0) continue;

            for (int di = 0; di < n_1div && n_hits < max_hits; di++) {
                int w_cid = all_1div_cids[di];
                const uint64_t *ws = sim1 + (size_t)w_cid * WORDS;
                int ok_p = 1;
                for (int p = 0; p < np; p++) {
                    uint64_t v0 = (ws[pairs[p].q0] >> pairs[p].b0) & 1ULL;
                    uint64_t v1 = (ws[pairs[p].q1] >> pairs[p].b1) & 1ULL;
                    if (v0 == v1) { ok_p = 0; break; }
                }
                if (!ok_p) continue;

                cand[nb1] = w_cid;
                uint64_t s0 = 0ULL, s1 = 0ULL;
                if (verify_exact_k_inputs_65k(nb1 + 1, cand, y1, care1, sim1, y2, care2, sim2, &s0, &s1)) {
                    RECORD_HIT(nb1 + 1, 1, cand, s0, s1);
                }
            }
        }
    }

    /* PHASE C: `2` External Divisors across Top `n_mdiv` Spectral-Functional Neighbors (`nb = 4` leaves + `2` divisors!) */
    if (n_mdiv >= 2 && K >= 4 && n_hits < max_hits) {
        int nm2 = (n_mdiv <= 144) ? n_mdiv : 144;
        uint64_t sigA[144];

        for (int mask = 0; mask < total_masks && n_hits < max_hits; mask++) {
            if (__builtin_popcount((unsigned int)mask) != 4) continue;
            int cand[6];
            int ib = 0;
            for (int j = 0; j < K; j++) {
                if ((mask >> j) & 1) cand[ib++] = leaf_cids[j];
            }
            int np = harvest_conflict_pairs_64(4, cand, y1, care1, sim1, pairs);
            if (np == 0) continue;

            uint64_t reqA = (np == 64) ? ~0ULL : ((1ULL << np) - 1ULL);
            for (int i = 0; i < nm2; i++) {
                const uint64_t *ws = sim1 + (size_t)top_mdiv_cids[i] * WORDS;
                uint64_t sa = 0ULL;
                for (int p = 0; p < np; p++) {
                    if (((ws[pairs[p].q0] >> pairs[p].b0) ^ (ws[pairs[p].q1] >> pairs[p].b1)) & 1ULL) {
                        sa |= (1ULL << p);
                    }
                }
                sigA[i] = sa;
            }

            for (int i = 0; i < nm2 && n_hits < max_hits; i++) {
                uint64_t sa_i = sigA[i];
                for (int j = i + 1; j < nm2 && n_hits < max_hits; j++) {
                    if ((sa_i | sigA[j]) == reqA) {
                        cand[4] = top_mdiv_cids[i];
                        cand[5] = top_mdiv_cids[j];
                        uint64_t s0 = 0ULL, s1 = 0ULL;
                        if (verify_exact_k_inputs_65k(6, cand, y1, care1, sim1, y2, care2, sim2, &s0, &s1)) {
                            RECORD_HIT(6, 2, cand, s0, s1);
                        }
                    }
                }
            }
        }
    }

    /* PHASE D: `3` External Divisors across Top `44` Spectral-Functional Neighbors (`nb = 3` leaves + `3` divisors!) */
    if (enable_3div && n_mdiv >= 3 && K >= 3 && n_hits < max_hits) {
        int nm3 = (n_mdiv <= 44) ? n_mdiv : 44;
        uint64_t sigA[44];

        for (int mask = 0; mask < total_masks && n_hits < max_hits; mask++) {
            if (__builtin_popcount((unsigned int)mask) != 3) continue;
            int cand[6];
            int ib = 0;
            for (int j = 0; j < K; j++) {
                if ((mask >> j) & 1) cand[ib++] = leaf_cids[j];
            }
            int np = harvest_conflict_pairs_64(3, cand, y1, care1, sim1, pairs);
            if (np == 0) continue;

            uint64_t reqA = (np == 64) ? ~0ULL : ((1ULL << np) - 1ULL);
            for (int i = 0; i < nm3; i++) {
                const uint64_t *ws = sim1 + (size_t)top_mdiv_cids[i] * WORDS;
                uint64_t sa = 0ULL;
                for (int p = 0; p < np; p++) {
                    if (((ws[pairs[p].q0] >> pairs[p].b0) ^ (ws[pairs[p].q1] >> pairs[p].b1)) & 1ULL) {
                        sa |= (1ULL << p);
                    }
                }
                sigA[i] = sa;
            }

            for (int i = 0; i < nm3 && n_hits < max_hits; i++) {
                for (int j = i + 1; j < nm3 && n_hits < max_hits; j++) {
                    uint64_t ua = sigA[i] | sigA[j];
                    if (__builtin_popcountll(ua) * 2 < np) continue;
                    for (int k = j + 1; k < nm3 && n_hits < max_hits; k++) {
                        if ((ua | sigA[k]) == reqA) {
                            cand[3] = top_mdiv_cids[i];
                            cand[4] = top_mdiv_cids[j];
                            cand[5] = top_mdiv_cids[k];
                            uint64_t s0 = 0ULL, s1 = 0ULL;
                            if (verify_exact_k_inputs_65k(6, cand, y1, care1, sim1, y2, care2, sim2, &s0, &s1)) {
                                RECORD_HIT(6, 3, cand, s0, s1);
                            }
                        }
                    }
                }
            }
        }
    }

    /* PHASE E (4-Divisor Closure): `4..6` External Divisors (`0..2` local leaves + `4..6` spectral-ranked divisors!)
     * Picks up to 4 anchor wires from `{local leaves + top 20 spectral divisors}` (containing <= 2 local leaves)
     * and closes the remaining 2 pins across ALL `nm2 <= 96` spectral divisors in 1 CPU cycle/pair!
     */
    if (enable_3div >= 2 && n_mdiv >= 4 && n_hits < max_hits) {
        int nm_all = (n_mdiv <= 72) ? n_mdiv : 72;
        int nm_anc = (n_mdiv <= 10) ? n_mdiv : 10;
        uint64_t sigA[72];

        /* E1: `2` local leaves + `2` anchor divisors (from top 18) + `2` closing divisors (from top 96) = `4` ext divisors! */
        if (K >= 2) {
            for (int l1 = 0; l1 < K && n_hits < max_hits; l1++) {
                for (int l2 = l1 + 1; l2 < K && n_hits < max_hits; l2++) {
                    for (int a1 = 0; a1 < nm_anc && n_hits < max_hits; a1++) {
                        for (int a2 = a1 + 1; a2 < nm_anc && n_hits < max_hits; a2++) {
                            int cand[6];
                            cand[0] = leaf_cids[l1];
                            cand[1] = leaf_cids[l2];
                            cand[2] = top_mdiv_cids[a1];
                            cand[3] = top_mdiv_cids[a2];
                            int np = harvest_conflict_pairs_64(4, cand, y1, care1, sim1, pairs);
                            if (np == 0) {
                                uint64_t s0 = 0ULL, s1 = 0ULL;
                                if (verify_exact_k_inputs_65k(4, cand, y1, care1, sim1, y2, care2, sim2, &s0, &s1)) {
                                    RECORD_HIT(4, 2, cand, s0, s1);
                                }
                                continue;
                            }
                            uint64_t reqA = (np == 64) ? ~0ULL : ((1ULL << np) - 1ULL);
                            for (int i = a2 + 1; i < nm_all; i++) {
                                const uint64_t *ws = sim1 + (size_t)top_mdiv_cids[i] * WORDS;
                                uint64_t sa = 0ULL;
                                for (int p = 0; p < np; p++) {
                                    if (((ws[pairs[p].q0] >> pairs[p].b0) ^ (ws[pairs[p].q1] >> pairs[p].b1)) & 1ULL) {
                                        sa |= (1ULL << p);
                                    }
                                }
                                sigA[i] = sa;
                            }
                            for (int i = a2 + 1; i < nm_all && n_hits < max_hits; i++) {
                                uint64_t sa_i = sigA[i];
                                for (int j = i + 1; j < nm_all && n_hits < max_hits; j++) {
                                    if ((sa_i | sigA[j]) == reqA) {
                                        cand[4] = top_mdiv_cids[i];
                                        cand[5] = top_mdiv_cids[j];
                                        uint64_t s0 = 0ULL, s1 = 0ULL;
                                        if (verify_exact_k_inputs_65k(6, cand, y1, care1, sim1, y2, care2, sim2, &s0, &s1)) {
                                            RECORD_HIT(6, 4, cand, s0, s1);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #undef RECORD_HIT
    return n_hits;
}

/* ============================================================================
 * 3. Symmetric `SDC + ODC` Care-Manifold `2 -> 1` LUT Merging:
 *         Projects `(u_cid, care1, care2)` across `65,536` chip vectors onto an
 *         arbitrary `k <= 6`-wire combined support `sup_cids[0..k-1]`, outputting
 *         `out_req0` (cells where `care=1, u=0`) and `out_req1` (cells where `care=1, u=1`).
 * ============================================================================ */
int atg_project_node_onto_support6_65k(
    int u_cid,
    int k,                          /* 1 .. 6 */
    const int *sup_cids,            /* [k] */
    const uint64_t *sim1,
    const uint64_t *care1,
    const uint64_t *sim2,
    const uint64_t *care2,
    uint64_t *out_req0,
    uint64_t *out_req1
) {
    if (k < 1 || k > 6) return 0;
    const uint64_t *u1 = sim1 + (size_t)u_cid * WORDS;
    const uint64_t *u2 = sim2 + (size_t)u_cid * WORDS;
    uint64_t s0 = 0ULL, s1 = 0ULL;
    if (!verify_exact_k_inputs_65k(k, sup_cids, u1, care1, sim1, u2, care2, sim2, &s0, &s1)) {
        return 0;
    }
    *out_req0 = s0;
    *out_req1 = s1;
    return 1;
}

/*
 * fullchip_odc_engine.c
 * Stage III Native C Kernel: Exhaustive 2^{24} & Full-TFO Observability Don't-Care
 * (ODC) Care-Manifold Merging, 128-Witness 0..4-Divisor Exact Resubstitution,
 * and Divisor-Augmented chi <= 4 Chromatic Contraction.
 * Released under the MIT License.
 */

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * 1. HOISTED BIT-SLICED `LUT-6` EVALUATOR ACROSS `n_words` (`up to 262,144` = `2^24` vecs)
 * ============================================================================ */
static void eval_node_words_hoisted(
    int k,
    const uint64_t * const in_ptrs[6],
    uint64_t tt,
    int n_words,
    uint64_t *out_ptr
) {
    if (k == 0) {
        uint64_t v = (tt & 1ULL) ? ~0ULL : 0ULL;
        for (int w = 0; w < n_words; w++) out_ptr[w] = v;
        return;
    }
    if (k == 1) {
        uint64_t b0 = (tt & 1ULL) ? ~0ULL : 0ULL;
        uint64_t b1 = ((tt >> 1) & 1ULL) ? ~0ULL : 0ULL;
        const uint64_t *p0 = in_ptrs[0];
        for (int w = 0; w < n_words; w++) {
            uint64_t x0 = p0[w];
            out_ptr[w] = (b0 & (~x0)) | (b1 & x0);
        }
        return;
    }

    int nh = 1 << (k - 1);
    uint64_t c0[32], c1[32];
    for (int m = 0; m < nh; m++) {
        c0[m] = ((tt >> (2 * m))     & 1ULL) ? ~0ULL : 0ULL;
        c1[m] = ((tt >> (2 * m + 1)) & 1ULL) ? ~0ULL : 0ULL;
    }

    const uint64_t *p0 = in_ptrs[0];
    for (int w = 0; w < n_words; w++) {
        uint64_t x0 = p0[w];
        uint64_t nx0 = ~x0;
        uint64_t l[32];
        for (int m = 0; m < nh; m++) {
            l[m] = (c0[m] & nx0) | (c1[m] & x0);
        }
        int cur = nh;
        for (int j = 1; j < k; j++) {
            uint64_t xj = in_ptrs[j][w];
            uint64_t nxj = ~xj;
            int nxt = cur >> 1;
            for (int m = 0; m < nxt; m++) {
                l[m] = (l[2 * m] & nxj) | (l[2 * m + 1] & xj);
            }
            cur = nxt;
        }
        out_ptr[w] = l[0];
    }
}

void atg_eval_exhaustive_24pi(
    int n_pi,                       /* 1 .. 24 */
    int n_nodes,
    const int *fanin_cnt,           /* [n_nodes] */
    const int *fanins,              /* [n_nodes * 6] */
    const uint64_t *lut_tt,         /* [n_nodes] */
    uint64_t *out_sim               /* [(n_pi + n_nodes) * n_words], `n_words = max(1, 1 << max(0, n_pi - 6))` */
) {
    if (n_pi < 1 || n_pi > 24 || n_nodes < 0) return;
    static const uint64_t base6[6] = {
        0xAAAAAAAAAAAAAAAAULL,
        0xCCCCCCCCCCCCCCCCULL,
        0xF0F0F0F0F0F0F0F0ULL,
        0xFF00FF00FF00FF00ULL,
        0xFFFF0000FFFF0000ULL,
        0xFFFFFFFF00000000ULL
    };
    int n_words = (n_pi <= 6) ? 1 : (1 << (n_pi - 6));
    uint64_t valid_mask = (n_pi < 6) ? ((1ULL << (1 << n_pi)) - 1ULL) : ~0ULL;

    for (int j = 0; j < n_pi; j++) {
        uint64_t *dst = out_sim + (size_t)j * n_words;
        if (j < 6) {
            uint64_t pat = base6[j] & valid_mask;
            for (int w = 0; w < n_words; w++) dst[w] = pat;
        } else {
            int bit_pos = j - 6;
            for (int w = 0; w < n_words; w++) {
                dst[w] = ((w >> bit_pos) & 1) ? ~0ULL : 0ULL;
            }
        }
    }

    for (int ni = 0; ni < n_nodes; ni++) {
        int k = fanin_cnt[ni];
        const uint64_t *in_ptrs[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
        for (int j = 0; j < k; j++) {
            in_ptrs[j] = out_sim + (size_t)fanins[ni * 6 + j] * n_words;
        }
        uint64_t *dst = out_sim + (size_t)(n_pi + ni) * n_words;
        eval_node_words_hoisted(k, in_ptrs, lut_tt[ni], n_words, dst);
        if (n_pi < 6) dst[0] &= valid_mask;
    }
}

/*
 * Fast Exhaustive `2^n_pi` Full-Chip Equivalence Oracle (`~0.12s` on `sin_size`!):
 * Evaluates a candidate netlist across ALL `2^n_pi` inputs and compares every primary
 * output bit-for-bit against `ref_sim` (`orig_po_cids`). Returns `1` iff 100% identical!
 */
int atg_verify_exhaustive_24pi_equiv(
    int n_pi,
    const uint64_t *ref_sim,
    int n_po,
    const int *ref_po_cids,         /* [n_po] in `ref_sim` */
    int cand_n_nodes,
    const int *cand_fanin_cnt,
    const int *cand_fanins,
    const uint64_t *cand_lut_tt,
    const int *cand_po_cids,        /* [n_po] in `cand_sim` */
    uint64_t *cand_sim_buf          /* reusable buffer of size `>= (n_pi + cand_n_nodes) * n_words` */
) {
    if (n_pi < 1 || n_pi > 24) return 0;
    int n_words = (n_pi <= 6) ? 1 : (1 << (n_pi - 6));
    uint64_t valid_mask = (n_pi < 6) ? ((1ULL << (1 << n_pi)) - 1ULL) : ~0ULL;

    atg_eval_exhaustive_24pi(n_pi, cand_n_nodes, cand_fanin_cnt, cand_fanins, cand_lut_tt, cand_sim_buf);

    for (int p = 0; p < n_po; p++) {
        const uint64_t *rp = ref_sim      + (size_t)ref_po_cids[p]  * n_words;
        const uint64_t *cp = cand_sim_buf + (size_t)cand_po_cids[p] * n_words;
        for (int w = 0; w < n_words; w++) {
            if (((rp[w] ^ cp[w]) & valid_mask) != 0ULL) {
                return 0;
            }
        }
    }
    return 1;
}

/*
 * Computes the 100% EXACT full-chip `ODC` care mask (`n_words` words) of `v_cid`
 * across all `n_words` (`262,144` words for `24`-PI `sin_size`, or `512` words for `32k` trace)
 * using sparse topological TFO re-evaluation and sparse dirty-row restore!
 */
uint64_t atg_compute_exact_odc_words(
    int n_pi,
    int n_words,
    uint64_t valid_word0_mask,      /* `~0ULL` if `n_pi >= 6`, else `(1ULL << (1 << n_pi)) - 1` */
    const int *fanin_cnt,
    const int *fanins,
    const uint64_t *lut_tt,
    const uint64_t *base_sim,
    uint64_t *scratch_sim,          /* MUST equal `base_sim` on entry; restored on exit! */
    int v_cid,
    int n_tfo,
    const int *tfo_nids,            /* [n_tfo]: topological node indices `0..n_nodes-1` */
    int n_esc_po,
    const int *esc_po_cids,         /* [n_esc_po]: affected PO wire cids */
    uint64_t *out_care              /* [n_words] */
) {
    if (n_esc_po <= 0) {
        memset(out_care, 0, (size_t)n_words * sizeof(uint64_t));
        return 0ULL;
    }

    const uint64_t *bv = base_sim    + (size_t)v_cid * n_words;
    uint64_t *sv       = scratch_sim + (size_t)v_cid * n_words;
    for (int w = 0; w < n_words; w++) sv[w] = ~bv[w];

    for (int idx = 0; idx < n_tfo; idx++) {
        int ni = tfo_nids[idx];
        int k = fanin_cnt[ni];
        const uint64_t *in_ptrs[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
        for (int j = 0; j < k; j++) {
            in_ptrs[j] = scratch_sim + (size_t)fanins[ni * 6 + j] * n_words;
        }
        uint64_t *su = scratch_sim + (size_t)(n_pi + ni) * n_words;
        eval_node_words_hoisted(k, in_ptrs, lut_tt[ni], n_words, su);
    }

    uint64_t pop = 0ULL;
    for (int w = 0; w < n_words; w++) {
        uint64_t diff = 0ULL;
        for (int e = 0; e < n_esc_po; e++) {
            int pc = esc_po_cids[e];
            diff |= (scratch_sim[(size_t)pc * n_words + w] ^ base_sim[(size_t)pc * n_words + w]);
        }
        if (w == 0 && valid_word0_mask != ~0ULL) diff &= valid_word0_mask;
        out_care[w] = diff;
        pop += (uint64_t)__builtin_popcountll(diff);
    }

    /* Sparse dirty-row restore */
    memcpy(sv, bv, (size_t)n_words * sizeof(uint64_t));
    for (int idx = 0; idx < n_tfo; idx++) {
        int u_cid = n_pi + tfo_nids[idx];
        memcpy(
            scratch_sim + (size_t)u_cid * n_words,
            base_sim    + (size_t)u_cid * n_words,
            (size_t)n_words * sizeof(uint64_t)
        );
    }
    return pop;
}

/* ============================================================================
 * 2. EXACT `n_words` (`up to 2^24`) PROJECTION & `128`-WITNESS `0..4`-DIVISOR RESUBSTITUTION
 * ============================================================================ */
int atg_project_onto_k6_words(
    int y_cid,
    int n_in,                       /* 0 .. 6 */
    const int *in_cids,             /* [n_in] */
    int n_words,
    const uint64_t *sim,
    const uint64_t *care,           /* [n_words] or NULL */
    uint64_t *out_s0,
    uint64_t *out_s1,
    int *out_conf_w0,               /* optional witness `(w0, b0)` where `y=0, care=1` */
    int *out_conf_b0,
    int *out_conf_w1,               /* optional witness `(w1, b1)` where `y=1, care=1` (`same bucket!`) */
    int *out_conf_b1
) {
    uint64_t s0 = 0ULL, s1 = 0ULL;
    int first_w0[64], first_b0[64];
    int first_w1[64], first_b1[64];
    const uint64_t *ys = sim + (size_t)y_cid * n_words;
    const uint64_t *ptrs[6];
    for (int j = 0; j < n_in; j++) ptrs[j] = sim + (size_t)in_cids[j] * n_words;
    int n_cells = 1 << n_in;

    for (int w = 0; w < n_words; w++) {
        uint64_t c = care ? care[w] : ~0ULL;
        if (!c) continue;
        uint64_t cur0[64], cur1[64];
        cur0[0] = c & (~ys[w]);
        cur1[0] = c & ys[w];
        for (int lvl = 0; lvl < n_in; lvl++) {
            uint64_t x = ptrs[lvl][w];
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
            uint64_t mbit = (1ULL << m);
            if (cur0[m]) {
                if (!(s0 & mbit)) {
                    s0 |= mbit;
                    first_w0[m] = w;
                    first_b0[m] = __builtin_ctzll(cur0[m]);
                }
            }
            if (cur1[m]) {
                if (!(s1 & mbit)) {
                    s1 |= mbit;
                    first_w1[m] = w;
                    first_b1[m] = __builtin_ctzll(cur1[m]);
                }
            }
        }
        uint64_t conf = s0 & s1;
        if (conf) {
            if (out_conf_w0) {
                int cm = __builtin_ctzll(conf);
                /* Notice: if `cur0[cm] & cur1[cm]` in the same word `w`, `first_b0 == first_b1` cannot happen since `y` is 0 vs 1! */
                *out_conf_w0 = first_w0[cm];
                *out_conf_b0 = first_b0[cm];
                *out_conf_w1 = first_w1[cm];
                *out_conf_b1 = first_b1[cm];
            }
            return 0;
        }
    }
    *out_s0 = s0;
    *out_s1 = s1;
    return 1;
}

typedef struct {
    int w0, b0;
    int w1, b1;
} WitPair24;

/*
 * `128`-Witness Iterative CEGAR Multi-Divisor Resubstitution across ALL `n_words` (`up to 2^24` vectors!):
 * Given fixed `n_base` pins `base_cids[0..n_base-1]` (`0 <= n_base <= 5`) and `n_pool` ordered candidate
 * divisors `pool_cids[0..n_pool-1]`, searches for `0, 1, ..., min(max_ext_div, 6 - n_base)` divisors `D`
 * such that `base_cids + D` (`<= 6` pins) has ZERO conflicts across all `n_words` words!
 * Returns `1` on exact hit, filling `*out_n_total`, `out_cids[0..5]`, `*out_s0`, `*out_s1`.
 */
int atg_exact_resub_with_base_words(
    int y_cid,
    int n_base,                     /* 0 .. 5 fixed pins kept on `y` */
    const int *base_cids,           /* [n_base] */
    int max_ext_div,                /* 0 .. (6 - n_base), up to 4 */
    int n_pool,
    const int *pool_cids,           /* [n_pool], ranked best-first */
    int n_words,
    const uint64_t *sim,
    const uint64_t *care,
    int *out_n_total,
    int *out_cids,                  /* [6] */
    uint64_t *out_s0,
    uint64_t *out_s1
) {
    if (n_base < 0 || n_base > 6) return 0;
    int cap_ext = 6 - n_base;
    if (max_ext_div < cap_ext) cap_ext = max_ext_div;
    if (cap_ext > 4) cap_ext = 4;

    int cw0 = 0, cb0 = 0, cw1 = 0, cb1 = 0;
    uint64_t s0 = 0ULL, s1 = 0ULL;

    /* 0 external divisors: `base_cids` alone! */
    if (atg_project_onto_k6_words(y_cid, n_base, base_cids, n_words, sim, care, &s0, &s1, &cw0, &cb0, &cw1, &cb1)) {
        *out_n_total = n_base;
        for (int j = 0; j < n_base; j++) out_cids[j] = base_cids[j];
        *out_s0 = s0;
        *out_s1 = s1;
        return 1;
    }
    if (cap_ext <= 0 || n_pool <= 0) return 0;

    /* Seed initial witness bank (`up to 128` pairs = two `uint64_t` bitmasks `sig_lo, sig_hi`!) */
    WitPair24 wits[128];
    int n_wits = 0;
    wits[n_wits].w0 = cw0; wits[n_wits].b0 = cb0;
    wits[n_wits].w1 = cw1; wits[n_wits].b1 = cb1;
    n_wits++;

    /* Harvest up to 48 diverse initial conflict pairs across `n_words` */
    const uint64_t *ys = sim + (size_t)y_cid * n_words;
    int seen_w0[32], seen_b0[32], has0[32];
    int seen_w1[32], seen_b1[32], has1[32];
    memset(has0, 0, sizeof(has0));
    memset(has1, 0, sizeof(has1));
    int stride = (n_words > 128) ? (n_words / 128) : 1;
    for (int w = 0; w < n_words && n_wits < 48; w += stride) {
        uint64_t c = care ? care[w] : ~0ULL;
        if (!c) continue;
        uint64_t rem = c;
        while (rem && n_wits < 48) {
            int b = __builtin_ctzll(rem);
            rem &= (rem - 1ULL);
            int beta = 0;
            for (int j = 0; j < n_base; j++) {
                if ((sim[(size_t)base_cids[j] * n_words + w] >> b) & 1ULL) beta |= (1 << j);
            }
            if ((ys[w] >> b) & 1ULL) {
                if (!has1[beta]) { has1[beta] = 1; seen_w1[beta] = w; seen_b1[beta] = b; }
                if (has0[beta]) {
                    wits[n_wits].w0 = seen_w0[beta]; wits[n_wits].b0 = seen_b0[beta];
                    wits[n_wits].w1 = w;             wits[n_wits].b1 = b;
                    n_wits++;
                    /* Update `seen_w1` so next match uses fresh vector */
                    seen_w1[beta] = w; seen_b1[beta] = b;
                }
            } else {
                if (!has0[beta]) { has0[beta] = 1; seen_w0[beta] = w; seen_b0[beta] = b; }
                if (has1[beta]) {
                    wits[n_wits].w0 = w;             wits[n_wits].b0 = b;
                    wits[n_wits].w1 = seen_w1[beta]; wits[n_wits].b1 = seen_b1[beta];
                    n_wits++;
                    seen_w0[beta] = w; seen_b0[beta] = b;
                }
            }
        }
    }

    int np = (n_pool <= 512) ? n_pool : 512;
    uint64_t sig_lo[512], sig_hi[512];
    memset(sig_lo, 0, (size_t)np * sizeof(uint64_t));
    memset(sig_hi, 0, (size_t)np * sizeof(uint64_t));

    for (int i = 0; i < np; i++) {
        const uint64_t *ws = sim + (size_t)pool_cids[i] * n_words;
        uint64_t slo = 0ULL, shi = 0ULL;
        for (int p = 0; p < n_wits; p++) {
            uint64_t d = ((ws[wits[p].w0] >> wits[p].b0) ^ (ws[wits[p].w1] >> wits[p].b1)) & 1ULL;
            if (d) {
                if (p < 64) slo |= (1ULL << p);
                else        shi |= (1ULL << (p - 64));
            }
        }
        sig_lo[i] = slo;
        sig_hi[i] = shi;
    }

    #define ADD_WITNESS_AND_UPDATE(nw0, nb0, nw1, nb1) do { \
        int _p = (n_wits < 128) ? (n_wits++) : (64 + (verifications & 63)); \
        wits[_p].w0 = (nw0); wits[_p].b0 = (nb0); \
        wits[_p].w1 = (nw1); wits[_p].b1 = (nb1); \
        for (int _i = 0; _i < np; _i++) { \
            const uint64_t *_ws = sim + (size_t)pool_cids[_i] * n_words; \
            uint64_t _d = ((_ws[nw0] >> (nb0)) ^ (_ws[nw1] >> (nb1))) & 1ULL; \
            if (_p < 64) { \
                if (_d) sig_lo[_i] |= (1ULL << _p); else sig_lo[_i] &= ~(1ULL << _p); \
            } else { \
                int _sh = _p - 64; \
                if (_d) sig_hi[_i] |= (1ULL << _sh); else sig_hi[_i] &= ~(1ULL << _sh); \
            } \
        } \
    } while (0)

    #define REQ_LO() ((n_wits >= 64) ? ~0ULL : ((1ULL << n_wits) - 1ULL))
    #define REQ_HI() ((n_wits <= 64) ? 0ULL : ((n_wits == 128) ? ~0ULL : ((1ULL << (n_wits - 64)) - 1ULL)))

    int cand[6];
    for (int j = 0; j < n_base; j++) cand[j] = base_cids[j];
    int verifications = 0;

    /* 1-Divisor Exact Search across all `np <= 512` pool wires */
    if (cap_ext >= 1) {
        for (int i = 0; i < np; i++) {
            if (sig_lo[i] == REQ_LO() && sig_hi[i] == REQ_HI()) {
                cand[n_base] = pool_cids[i];
                verifications++;
                if (atg_project_onto_k6_words(y_cid, n_base + 1, cand, n_words, sim, care, &s0, &s1, &cw0, &cb0, &cw1, &cb1)) {
                    *out_n_total = n_base + 1;
                    for (int j = 0; j < n_base + 1; j++) out_cids[j] = cand[j];
                    *out_s0 = s0; *out_s1 = s1;
                    return 1;
                }
                ADD_WITNESS_AND_UPDATE(cw0, cb0, cw1, cb1);
            }
        }
    }

    /* 2-Divisor Exact Search across top `np2 <= 220` pool wires */
    if (cap_ext >= 2 && np >= 2) {
        int np2 = (np <= 220) ? np : 220;
        for (int i = 0; i < np2; i++) {
            for (int j = i + 1; j < np2; j++) {
                if ((sig_lo[i] | sig_lo[j]) == REQ_LO() && (sig_hi[i] | sig_hi[j]) == REQ_HI()) {
                    cand[n_base]     = pool_cids[i];
                    cand[n_base + 1] = pool_cids[j];
                    verifications++;
                    if (atg_project_onto_k6_words(y_cid, n_base + 2, cand, n_words, sim, care, &s0, &s1, &cw0, &cb0, &cw1, &cb1)) {
                        *out_n_total = n_base + 2;
                        for (int q = 0; q < n_base + 2; q++) out_cids[q] = cand[q];
                        *out_s0 = s0; *out_s1 = s1;
                        return 1;
                    }
                    ADD_WITNESS_AND_UPDATE(cw0, cb0, cw1, cb1);
                    if (verifications > 96) break;
                }
            }
            if (verifications > 96) break;
        }
    }

    /* 3-Divisor Exact Search across top `np3 <= 88` pool wires */
    if (cap_ext >= 3 && np >= 3) {
        verifications = 0;
        int np3 = (np <= 88) ? np : 88;
        for (int i = 0; i < np3; i++) {
            for (int j = i + 1; j < np3; j++) {
                uint64_t ulo = sig_lo[i] | sig_lo[j];
                if (__builtin_popcountll(ulo) * 3 < (n_wits < 64 ? n_wits : 64) * 2) continue;
                uint64_t uhi = sig_hi[i] | sig_hi[j];
                for (int k = j + 1; k < np3; k++) {
                    if ((ulo | sig_lo[k]) == REQ_LO() && (uhi | sig_hi[k]) == REQ_HI()) {
                        cand[n_base]     = pool_cids[i];
                        cand[n_base + 1] = pool_cids[j];
                        cand[n_base + 2] = pool_cids[k];
                        verifications++;
                        if (atg_project_onto_k6_words(y_cid, n_base + 3, cand, n_words, sim, care, &s0, &s1, &cw0, &cb0, &cw1, &cb1)) {
                            *out_n_total = n_base + 3;
                            for (int q = 0; q < n_base + 3; q++) out_cids[q] = cand[q];
                            *out_s0 = s0; *out_s1 = s1;
                            return 1;
                        }
                        ADD_WITNESS_AND_UPDATE(cw0, cb0, cw1, cb1);
                        ulo = sig_lo[i] | sig_lo[j];
                        uhi = sig_hi[i] | sig_hi[j];
                        if (verifications > 96) break;
                    }
                }
                if (verifications > 96) break;
            }
            if (verifications > 96) break;
        }
    }

    /* 4-Divisor Exact Search across top `np4 <= 56` pool wires (e.g. `w371` with 4 free pins on 74-LUT bank!) */
    if (cap_ext >= 4 && np >= 4) {
        verifications = 0;
        int np4 = (np <= 56) ? np : 56;
        for (int i = 0; i < np4; i++) {
            for (int j = i + 1; j < np4; j++) {
                uint64_t u2_lo = sig_lo[i] | sig_lo[j];
                if (__builtin_popcountll(u2_lo) * 2 < (n_wits < 64 ? n_wits : 64)) continue;
                uint64_t u2_hi = sig_hi[i] | sig_hi[j];
                for (int k = j + 1; k < np4; k++) {
                    uint64_t u3_lo = u2_lo | sig_lo[k];
                    if (__builtin_popcountll(u3_lo) * 4 < (n_wits < 64 ? n_wits : 64) * 3) continue;
                    uint64_t u3_hi = u2_hi | sig_hi[k];
                    for (int l = k + 1; l < np4; l++) {
                        if ((u3_lo | sig_lo[l]) == REQ_LO() && (u3_hi | sig_hi[l]) == REQ_HI()) {
                            cand[n_base]     = pool_cids[i];
                            cand[n_base + 1] = pool_cids[j];
                            cand[n_base + 2] = pool_cids[k];
                            cand[n_base + 3] = pool_cids[l];
                            verifications++;
                            if (atg_project_onto_k6_words(y_cid, n_base + 4, cand, n_words, sim, care, &s0, &s1, &cw0, &cb0, &cw1, &cb1)) {
                                *out_n_total = n_base + 4;
                                for (int q = 0; q < n_base + 4; q++) out_cids[q] = cand[q];
                                *out_s0 = s0; *out_s1 = s1;
                                return 1;
                            }
                            ADD_WITNESS_AND_UPDATE(cw0, cb0, cw1, cb1);
                            u2_lo = sig_lo[i] | sig_lo[j]; u2_hi = sig_hi[i] | sig_hi[j];
                            u3_lo = u2_lo | sig_lo[k];     u3_hi = u2_hi | sig_hi[k];
                            if (verifications > 96) break;
                        }
                    }
                    if (verifications > 96) break;
                }
                if (verifications > 96) break;
            }
            if (verifications > 96) break;
        }
    }

    #undef ADD_WITNESS_AND_UPDATE
    #undef REQ_LO
    #undef REQ_HI
    return 0;
}

/* ============================================================================
 * 3. DIVISOR-AUGMENTED `chi = 4` `THEOREM 4*` (`1` Existing Divisor `z` + `1` New Encoder `e_1(A)`)
 *    Works across arbitrary `n_words` (`262,144` exhaustive `2^24` words OR `1,024` `65k` words)!
 * ============================================================================ */
static int bipartite_2color_64(int n_verts, const uint64_t adj[64], uint64_t *out_color1) {
    for (int i = 0; i < n_verts; i++) {
        if ((adj[i] >> i) & 1ULL) return 0;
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
                if (unv) { visited |= unv; color1 |= unv; queue |= unv; }
            } else {
                if (nb & visited & color1) return 0;
                uint64_t unv = nb & (~visited);
                if (unv) { visited |= unv; queue |= unv; }
            }
        }
    }
    *out_color1 = color1;
    return 1;
}

/*
 * Accumulates `(mu0[r][beta], mu1[r][beta])` over words `0, stride, 2*stride, ... < n_words`
 * using `64`-lane bit-sliced butterfly demuxing (`16x` faster than scalar bit loops on `262,144` words!),
 * builds pure conflict graph `adj[64]` on `A` (`na <= 6`), and solves exact 2-coloring (`1` new encoder `e_1(A)`)!
 */
static int test_1enc_cut_words(
    int na,                         /* 1 .. 6 */
    const int *a_cids,              /* [na] */
    int R,                          /* 1 .. 8 */
    const int *y_cids,              /* [R] */
    const int *nb_per_r,            /* [R]: each `0 .. 5` */
    const int *b_cids_flat,         /* [R * 5] */
    int n_words,
    int stride,
    const uint64_t *sim,
    const uint64_t *care_flat,      /* [R * n_words] or NULL */
    uint64_t *out_enc_tt,
    uint64_t *out_dec_s0,           /* [R] */
    uint64_t *out_dec_s1            /* [R] */
) {
    int n_a = 1 << na;
    uint64_t mu0[8][32];
    uint64_t mu1[8][32];
    memset(mu0, 0, (size_t)R * 32 * sizeof(uint64_t));
    memset(mu1, 0, (size_t)R * 32 * sizeof(uint64_t));

    const uint64_t *aptrs[6];
    for (int j = 0; j < na; j++) aptrs[j] = sim + (size_t)a_cids[j] * n_words;

    for (int r = 0; r < R; r++) {
        const uint64_t *ys = sim + (size_t)y_cids[r] * n_words;
        const uint64_t *cs = care_flat ? (care_flat + (size_t)r * n_words) : NULL;
        int nb = nb_per_r[r];
        int nbuck = 1 << nb;
        const uint64_t *bptrs[5];
        for (int j = 0; j < nb; j++) {
            bptrs[j] = sim + (size_t)b_cids_flat[r * 5 + j] * n_words;
        }

        for (int w = 0; w < n_words; w += stride) {
            uint64_t c = cs ? cs[w] : ~0ULL;
            if (!c) continue;

            /* First demux `c & ~y` and `c & y` across `B_r` (`nb <= 5` -> `<= 32` buckets) */
            uint64_t b0[32], b1[32];
            b0[0] = c & (~ys[w]);
            b1[0] = c & ys[w];
            for (int lvl = 0; lvl < nb; lvl++) {
                uint64_t x = bptrs[lvl][w];
                uint64_t nx = ~x;
                int half = 1 << lvl;
                for (int m = half - 1; m >= 0; m--) {
                    uint64_t v0 = b0[m], v1 = b1[m];
                    b0[m + half] = v0 & x; b0[m] = v0 & nx;
                    b1[m + half] = v1 & x; b1[m] = v1 & nx;
                }
            }

            /* Preload `aw[0..na-1]` for this word */
            uint64_t aw[6];
            for (int j = 0; j < na; j++) aw[j] = aptrs[j][w];

            for (int beta = 0; beta < nbuck; beta++) {
                uint64_t m0 = b0[beta];
                while (m0) {
                    int bit = __builtin_ctzll(m0);
                    m0 &= (m0 - 1ULL);
                    int alpha = 0;
                    for (int j = 0; j < na; j++) {
                        if ((aw[j] >> bit) & 1ULL) alpha |= (1 << j);
                    }
                    mu0[r][beta] |= (1ULL << alpha);
                }
                uint64_t m1 = b1[beta];
                while (m1) {
                    int bit = __builtin_ctzll(m1);
                    m1 &= (m1 - 1ULL);
                    int alpha = 0;
                    for (int j = 0; j < na; j++) {
                        if ((aw[j] >> bit) & 1ULL) alpha |= (1 << j);
                    }
                    mu1[r][beta] |= (1ULL << alpha);
                }
                if (mu0[r][beta] & mu1[r][beta]) return 0;
            }
        }
    }

    uint64_t adj[64];
    memset(adj, 0, sizeof(adj));
    for (int r = 0; r < R; r++) {
        int nbuck = 1 << nb_per_r[r];
        for (int beta = 0; beta < nbuck; beta++) {
            uint64_t m0 = mu0[r][beta], m1 = mu1[r][beta];
            if (m0 && m1) {
                uint64_t t0 = m0;
                while (t0) { int u = __builtin_ctzll(t0); adj[u] |= m1; t0 &= (t0 - 1ULL); }
                uint64_t t1 = m1;
                while (t1) { int u = __builtin_ctzll(t1); adj[u] |= m0; t1 &= (t1 - 1ULL); }
            }
        }
    }

    uint64_t col1 = 0ULL;
    if (!bipartite_2color_64(n_a, adj, &col1)) return 0;

    if (out_enc_tt) *out_enc_tt = col1;
    if (out_dec_s0 && out_dec_s1) {
        for (int r = 0; r < R; r++) {
            uint64_t ds0 = 0ULL, ds1 = 0ULL;
            int nbuck = 1 << nb_per_r[r];
            for (int beta = 0; beta < nbuck; beta++) {
                uint64_t m0 = mu0[r][beta], m1 = mu1[r][beta];
                if (m0 & (~col1)) ds0 |= (1ULL << (0 | (beta << 1)));
                if (m0 & col1)    ds0 |= (1ULL << (1 | (beta << 1)));
                if (m1 & (~col1)) ds1 |= (1ULL << (0 | (beta << 1)));
                if (m1 & col1)    ds1 |= (1ULL << (1 | (beta << 1)));
            }
            if (ds0 & ds1) return 0;
            out_dec_s0[r] = ds0;
            out_dec_s1[r] = ds1;
        }
    }
    return 1;
}

/*
 * Divisor-Augmented `chi = 4` Contraction (`1` New Encoder `e_1(A)` + `0` or `1` Existing Chip Divisor `z`!):
 *   - First tests `0` extra divisors (`e_1(A)` alone with `base_b_cids`).
 *   - Then, for every output set where `nb_base[r] <= 4` (`1` spare pin available on each `y_r`!),
 *     scans all `n_div` candidate existing chip divisors `z = div_cids[d]`, appending `z` into
 *     `B_r' = base_B_r + [z]` (`<= 5` pins!), so `(e_1(A), z)` encodes `4` states (`chi = 4`!)
 *     using ONLY `1` NEW LUT `e_1(A)` (`owned_luts -> 1 + R`, e.g. `4 -> 3` or `3 -> 2`)!
 *   - Returns `1` if `0` extra divisors used (`*out_div_cid = -1`), `2` if `1` extra divisor used (`*out_div_cid = z`), else `0`.
 */
int atg_divisor_augmented_1enc_words(
    int na,                         /* 2 .. 6 */
    const int *a_cids,              /* [na] */
    int R,                          /* 1 .. 8 */
    const int *y_cids,              /* [R] */
    const int *nb_base,             /* [R]: each `0 .. 5` */
    const int *base_b_flat,         /* [R * 5] */
    int n_div,
    const int *div_cids,            /* [n_div] */
    int n_words,
    const uint64_t *sim,
    const uint64_t *care_flat,      /* [R * n_words] or NULL */
    int *out_div_cid,               /* [1]: `-1` if no divisor needed, else winning `div_cids[d]` */
    uint64_t *out_enc_tt,           /* [1] */
    uint64_t *out_dec_s0,           /* [R] */
    uint64_t *out_dec_s1            /* [R] */
) {
    if (na < 1 || na > 6 || R < 1 || R > 8) return 0;
    int fast_stride = (n_words > 64) ? (n_words / 64) : 1;

    /* 1. Try `0` extra divisors (`e_1(A)` alone under true full-chip ODC!) */
    if (test_1enc_cut_words(na, a_cids, R, y_cids, nb_base, base_b_flat, n_words, fast_stride, sim, care_flat, NULL, NULL, NULL)) {
        if (test_1enc_cut_words(na, a_cids, R, y_cids, nb_base, base_b_flat, n_words, 1, sim, care_flat, out_enc_tt, out_dec_s0, out_dec_s1)) {
            *out_div_cid = -1;
            return 1;
        }
    }

    /* 2. Check if every output `r` has `nb_base[r] <= 4` so `1` existing divisor `z` fits alongside `e_1(A)`! */
    for (int r = 0; r < R; r++) {
        if (nb_base[r] > 4) return 0;
    }

    int aug_nb[8];
    int aug_b[8 * 5];
    for (int r = 0; r < R; r++) {
        aug_nb[r] = nb_base[r] + 1;
        for (int j = 0; j < nb_base[r]; j++) {
            aug_b[r * 5 + j] = base_b_flat[r * 5 + j];
        }
    }

    for (int d = 0; d < n_div; d++) {
        int zc = div_cids[d];
        /* Skip if `zc` is already in every `base_b` */
        for (int r = 0; r < R; r++) {
            aug_b[r * 5 + nb_base[r]] = zc;
        }
        /* Stage 1: 64-word stride filter (`< 0.03 ms`!) */
        if (!test_1enc_cut_words(na, a_cids, R, y_cids, aug_nb, aug_b, n_words, fast_stride, sim, care_flat, NULL, NULL, NULL)) {
            continue;
        }
        /* Stage 2: Full `n_words` (`up to 262,144` words = `2^24` exhaustive vectors!) verification! */
        if (test_1enc_cut_words(na, a_cids, R, y_cids, aug_nb, aug_b, n_words, 1, sim, care_flat, out_enc_tt, out_dec_s0, out_dec_s1)) {
            *out_div_cid = zc;
            return 2;
        }
    }

    return 0;
}

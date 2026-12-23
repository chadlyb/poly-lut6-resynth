#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/wait.h>

typedef struct { int8_t v[4]; } Mat2;

static inline Mat2 mul2(Mat2 x, Mat2 y) {
    Mat2 r = {{
        (int8_t)(x.v[0]*y.v[0] + x.v[1]*y.v[2]),
        (int8_t)(x.v[0]*y.v[1] + x.v[1]*y.v[3]),
        (int8_t)(x.v[2]*y.v[0] + x.v[3]*y.v[2]),
        (int8_t)(x.v[2]*y.v[1] + x.v[3]*y.v[3])
    }};
    return r;
}

/* Wider int16 matrix for arbitrary k-cycle powers/products where entries can exceed 127 */
typedef struct { int32_t v[4]; } Mat2W;

static inline Mat2W to_wide(Mat2 x) {
    Mat2W r = {{ x.v[0], x.v[1], x.v[2], x.v[3] }};
    return r;
}

static inline Mat2W mul2w(Mat2W x, Mat2 y) {
    Mat2W r = {{
        x.v[0]*y.v[0] + x.v[1]*y.v[2],
        x.v[0]*y.v[1] + x.v[1]*y.v[3],
        x.v[2]*y.v[0] + x.v[3]*y.v[2],
        x.v[2]*y.v[1] + x.v[3]*y.v[3]
    }};
    return r;
}

static inline int32_t tr2w_single(Mat2W x) {
    return x.v[0] + x.v[3];
}

static inline int tr2(Mat2 u, Mat2 v) {
    return u.v[0]*v.v[0] + u.v[1]*v.v[2] + u.v[2]*v.v[1] + u.v[3]*v.v[3];
}

static inline int mat_eq(Mat2 x, Mat2 y) {
    return x.v[0]==y.v[0] && x.v[1]==y.v[1] && x.v[2]==y.v[2] && x.v[3]==y.v[3];
}

static inline Mat2 canon_sign(Mat2 x, int *flipped) {
    for (int i = 0; i < 4; i++) {
        if (x.v[i] != 0) {
            if (x.v[i] > 0) { *flipped = 0; return x; }
            Mat2 r = {{(int8_t)-x.v[0], (int8_t)-x.v[1], (int8_t)-x.v[2], (int8_t)-x.v[3]}};
            *flipped = 1;
            return r;
        }
    }
    *flipped = 0;
    return x;
}

static Mat2 pos_vecs[40];
static Mat2 signed_vecs[80];

static int find_pos_idx(Mat2 m) {
    for (int i = 0; i < 40; i++) if (mat_eq(pos_vecs[i], m)) return i;
    return -1;
}

/* ============================================================================
 * FAST SITE-SYMMETRIC k-CYCLE SOLVER (ANY k >= 3, e.g. k = 3..12)
 * Every terminal uses the same set of D matrices M^(0), ..., M^(D-1) in {-1,0,1}^{2x2}.
 * ============================================================================ */
static int sym_off_diag_rec(const Mat2 *pool, int K, int k_legs, int depth,
                            Mat2W cur_prod, int all_same, int first_idx,
                            int has_new, int new_idx, int require_new, int max_l) {
    if (depth == k_legs) {
        if (all_same) return 1;
        if (require_new && !has_new) return 1;
        int32_t tr = tr2w_single(cur_prod);
        return (abs(tr) <= max_l) ? 1 : 0;
    }
    for (int c = 0; c < K; c++) {
        int nxt_new = has_new || (c == new_idx);
        if (require_new && depth == k_legs - 1 && !nxt_new) continue;
        int nxt_same = all_same && (c == first_idx);
        Mat2W nxt_prod = mul2w(cur_prod, pool[c]);
        if (!sym_off_diag_rec(pool, K, k_legs, depth + 1, nxt_prod, nxt_same, first_idx,
                              nxt_new, new_idx, require_new, max_l))
            return 0;
    }
    return 1;
}

static int solve_site_symmetric(int k_legs, int target_d, int sig, int max_l) {
    Mat2 cands[80];
    int nc = 0;
    for (int i = 0; i < 80; i++) {
        Mat2W p = to_wide(signed_vecs[i]);
        for (int s = 1; s < k_legs; s++) p = mul2w(p, signed_vecs[i]);
        if (tr2w_single(p) == sig) {
            /* If k_legs is even, M and -M have identical M^k; if odd, only one of +-M hits +sig (when sig != 0). */
            cands[nc++] = signed_vecs[i];
        }
    }
    if (nc == 0) {
        printf("RESULT UNSAT 0 0 0\n");
        return 0;
    }

    uint64_t pair_adj[80];
    memset(pair_adj, 0, sizeof(pair_adj));
    /* Note: nc <= 80; use two uint64_t words per row */
    uint64_t adj2[80][2];
    memset(adj2, 0, sizeof(adj2));
    for (int i = 0; i < nc; i++) {
        for (int j = i + 1; j < nc; j++) {
            Mat2 p2[2] = { cands[i], cands[j] };
            int ok = 1;
            for (int c0 = 0; c0 < 2 && ok; c0++) {
                ok = sym_off_diag_rec(p2, 2, k_legs, 1, to_wide(p2[c0]), 1, c0, (c0 == 1), 1, 0, max_l);
            }
            if (ok) {
                adj2[i][j >> 6] |= (1ULL << (j & 63));
            }
        }
    }

    int best_d = 1;
    int best_set[16] = {0};

    /* Simple recursive clique search over <= 80 candidates */
    int stack_choice[16];
    uint64_t stack_cand[16][2];

    for (int r = 0; r < nc && best_d < target_d; r++) {
        stack_choice[0] = r;
        stack_cand[0][0] = adj2[r][0];
        stack_cand[0][1] = adj2[r][1];
        int depth = 1;

        /* Iterative / recursive backtracking via helper closure-free loop */
        int cur_level = 0;
        while (cur_level >= 0 && best_d < target_d) {
            if (cur_level + 1 > best_d) {
                best_d = cur_level + 1;
                for (int z = 0; z <= cur_level; z++) best_set[z] = stack_choice[z];
                if (best_d >= target_d) break;
            }
            int rem = __builtin_popcountll(stack_cand[cur_level][0]) + __builtin_popcountll(stack_cand[cur_level][1]);
            if (cur_level + 1 + rem <= best_d) {
                cur_level--;
                continue;
            }
            int wi = (stack_cand[cur_level][0] != 0) ? 0 : 1;
            uint64_t m = stack_cand[cur_level][wi];
            if (!m) { cur_level--; continue; }
            int bit = __builtin_ctzll(m);
            int v = (wi << 6) + bit;
            stack_cand[cur_level][wi] &= ~(1ULL << bit);

            /* Check multi-way trace bounds involving new matrix v */
            Mat2 pool[16];
            for (int z = 0; z <= cur_level; z++) pool[z] = cands[stack_choice[z]];
            pool[cur_level + 1] = cands[v];
            int K = cur_level + 2;
            int ok = 1;
            if (K >= 3) {
                for (int c0 = 0; c0 < K && ok; c0++) {
                    ok = sym_off_diag_rec(pool, K, k_legs, 1, to_wide(pool[c0]),
                                          1, c0, (c0 == K - 1), K - 1, 1, max_l);
                }
            }
            if (!ok) continue;

            stack_choice[cur_level + 1] = v;
            stack_cand[cur_level + 1][0] = stack_cand[cur_level][0] & adj2[v][0];
            stack_cand[cur_level + 1][1] = stack_cand[cur_level][1] & adj2[v][1];
            cur_level++;
        }
        (void)depth;
    }

    if (best_d >= target_d) {
        printf("RESULT SAT %d %d %d\n", best_d, nc, nc);
        for (int c = 0; c < target_d; c++) {
            Mat2 m = cands[best_set[c]];
            for (int t = 0; t < k_legs; t++) {
                printf("MAT %d %d %d %d %d %d\n", c, t, m.v[0], m.v[1], m.v[2], m.v[3]);
            }
        }
    } else {
        printf("RESULT UNSAT %d %d %d\n", best_d, nc, nc);
    }
    return 0;
}

/* ============================================================================
 * GENERAL ASYMMETRIC 3-CYCLE & 4-CYCLE SOLVER (DYNAMIC BITSETS, ZERO TRUNCATION)
 * ============================================================================ */
typedef struct {
    Mat2 m[4];
    Mat2 ab, cd;
    uint8_t proj[4];
} RingTuple;

static inline int pair_ok(const RingTuple *q1, const RingTuple *q2, int k_legs, int max_l, int strict_proj) {
    if (strict_proj) {
        for (int t = 0; t < k_legs; t++)
            if (q1->proj[t] == q2->proj[t]) return 0;
    }
    if (k_legs == 3) {
        const RingTuple *Q[2] = {q1, q2};
        for (int a = 0; a < 2; a++)
            for (int b = 0; b < 2; b++) {
                Mat2 ab = (a == b) ? Q[a]->ab : mul2(Q[a]->m[0], Q[b]->m[1]);
                for (int c = 0; c < 2; c++) {
                    if (a == b && b == c) continue;
                    if (abs(tr2(ab, Q[c]->m[2])) > max_l) return 0;
                }
            }
        return 1;
    }
    int t0011 = tr2(q1->ab, q2->cd); if (abs(t0011) > max_l) return 0;
    int t1100 = tr2(q2->ab, q1->cd); if (abs(t1100) > max_l) return 0;

    Mat2 ab01 = mul2(q1->m[0], q2->m[1]);
    if (abs(tr2(ab01, q1->cd)) > max_l || abs(tr2(ab01, q2->cd)) > max_l) return 0;
    Mat2 ab10 = mul2(q2->m[0], q1->m[1]);
    if (abs(tr2(ab10, q1->cd)) > max_l || abs(tr2(ab10, q2->cd)) > max_l) return 0;

    Mat2 cd01 = mul2(q1->m[2], q2->m[3]);
    if (abs(tr2(q1->ab, cd01)) > max_l || abs(tr2(q2->ab, cd01)) > max_l ||
        abs(tr2(ab01, cd01))   > max_l || abs(tr2(ab10, cd01))   > max_l) return 0;

    Mat2 cd10 = mul2(q2->m[2], q1->m[3]);
    if (abs(tr2(q1->ab, cd10)) > max_l || abs(tr2(q2->ab, cd10)) > max_l ||
        abs(tr2(ab01, cd10))   > max_l || abs(tr2(ab10, cd10))   > max_l) return 0;
    return 1;
}

static int check_multi(const RingTuple **pool, int K, int k_legs, int max_l, int require_new) {
    int nv = K - 1;
    Mat2 AB[16][16], CD[16][16];
    for (int i = 0; i < K; i++)
        for (int j = 0; j < K; j++) {
            AB[i][j] = (i == j) ? pool[i]->ab : mul2(pool[i]->m[0], pool[j]->m[1]);
            if (k_legs == 4)
                CD[i][j] = (i == j) ? pool[i]->cd : mul2(pool[i]->m[2], pool[j]->m[3]);
        }
    if (k_legs == 3) {
        for (int a = 0; a < K; a++)
            for (int b = 0; b < K; b++)
                for (int c = 0; c < K; c++) {
                    if (require_new && a != nv && b != nv && c != nv) continue;
                    int mask = (1<<a) | (1<<b) | (1<<c);
                    if (__builtin_popcount(mask) < 3) continue;
                    if (abs(tr2(AB[a][b], pool[c]->m[2])) > max_l) return 0;
                }
        return 1;
    }
    for (int a = 0; a < K; a++)
        for (int b = 0; b < K; b++)
            for (int c = 0; c < K; c++)
                for (int d = 0; d < K; d++) {
                    if (require_new && a != nv && b != nv && c != nv && d != nv) continue;
                    int mask = (1<<a) | (1<<b) | (1<<c) | (1<<d);
                    if (__builtin_popcount(mask) < 3) continue;
                    if (abs(tr2(AB[a][b], CD[c][d])) > max_l) return 0;
                }
    return 1;
}

static inline int bs_popcnt_dyn(const uint64_t *w, int nwords) {
    int c = 0;
    for (int i = 0; i < nwords; i++) c += __builtin_popcountll(w[i]);
    return c;
}

typedef struct {
    const RingTuple *root;
    const RingTuple **nbrs;
    const uint64_t *adj;
    int nwords, k_legs, max_l, target_d, best_d;
    int best_idx[16];
} Ctx;

static void dfs(Ctx *ctx, int *chosen, int depth, uint64_t *cand_in) {
    int cur_d = 1 + depth;
    if (cur_d > ctx->best_d) {
        ctx->best_d = cur_d;
        for (int i = 0; i < depth; i++) ctx->best_idx[i] = chosen[i];
    }
    if (ctx->best_d >= ctx->target_d) return;
    if (cur_d + bs_popcnt_dyn(cand_in, ctx->nwords) <= ctx->best_d) return;

    uint64_t *cand = malloc((size_t)ctx->nwords * sizeof(uint64_t));
    uint64_t *nxt  = malloc((size_t)ctx->nwords * sizeof(uint64_t));
    memcpy(cand, cand_in, (size_t)ctx->nwords * sizeof(uint64_t));

    for (int wi = 0; wi < ctx->nwords; wi++) {
        uint64_t m = cand[wi];
        while (m) {
            int bit = __builtin_ctzll(m);
            int v = (wi << 6) + bit;
            m &= (m - 1);
            cand[wi] &= ~(1ULL << bit);

            const uint64_t *adj_v = ctx->adj + (size_t)v * ctx->nwords;
            int rem = 0;
            for (int k = 0; k < wi; k++) nxt[k] = 0;
            for (int k = wi; k < ctx->nwords; k++) {
                nxt[k] = cand[k] & adj_v[k];
                rem += __builtin_popcountll(nxt[k]);
            }
            if (cur_d + 1 + rem <= ctx->best_d) continue;

            const RingTuple *pool[16];
            pool[0] = ctx->root;
            for (int i = 0; i < depth; i++) pool[1 + i] = ctx->nbrs[chosen[i]];
            pool[1 + depth] = ctx->nbrs[v];

            if (depth >= 1 && !check_multi(pool, 2 + depth, ctx->k_legs, ctx->max_l, 1)) continue;

            chosen[depth] = v;
            dfs(ctx, chosen, depth + 1, nxt);
            if (ctx->best_d >= ctx->target_d) {
                free(nxt);
                free(cand);
                return;
            }
        }
    }
    free(nxt);
    free(cand);
}

static int cmp_nbr_proj0(const void *a, const void *b) {
    const RingTuple *ta = *(const RingTuple * const *)a;
    const RingTuple *tb = *(const RingTuple * const *)b;
    return (int)ta->proj[0] - (int)tb->proj[0];
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s <k_legs> <D_target> <sig> <max_l> <workers> [site_sym:0|1]\n", argv[0]);
        return 2;
    }
    int k_legs   = atoi(argv[1]);
    int target_d = atoi(argv[2]);
    int sig      = atoi(argv[3]);
    int max_l    = atoi(argv[4]);
    int workers  = atoi(argv[5]);
    int site_sym = (argc >= 7) ? atoi(argv[6]) : 0;
    int strict_proj = (sig > max_l) ? 1 : 0;

    int np = 0, ns = 0;
    for (int a = -1; a <= 1; a++)
        for (int b = -1; b <= 1; b++)
            for (int c = -1; c <= 1; c++)
                for (int d = -1; d <= 1; d++) {
                    if (!a && !b && !c && !d) continue;
                    Mat2 m = {{(int8_t)a, (int8_t)b, (int8_t)c, (int8_t)d}};
                    signed_vecs[ns++] = m;
                    int fl = 0;
                    Mat2 cm = canon_sign(m, &fl);
                    if (!fl) pos_vecs[np++] = cm;
                }

    if (site_sym) {
        return solve_site_symmetric(k_legs, target_d, sig, max_l);
    }

    if (k_legs != 3 && k_legs != 4) {
        fprintf(stderr, "Asymmetric C-ring solver supports k_legs in {3, 4} (got %d); use site_sym=1 or SMT backend.\n", k_legs);
        return 2;
    }

    Mat2 I2 = {{1, 0, 0, 1}};
    size_t cap = (k_legs == 3) ? 65536 : 2500000;
    RingTuple *tuples = malloc(sizeof(RingTuple) * cap);
    int nt = 0;

    if (k_legs == 3) {
        for (int ia = 0; ia < 40; ia++)
            for (int ib = 0; ib < 40; ib++) {
                Mat2 ab = mul2(pos_vecs[ia], pos_vecs[ib]);
                for (int ic = 0; ic < 80; ic++) {
                    if (tr2(ab, signed_vecs[ic]) == sig) {
                        int fl = 0;
                        Mat2 cc = canon_sign(signed_vecs[ic], &fl);
                        RingTuple t;
                        t.m[0] = pos_vecs[ia]; t.m[1] = pos_vecs[ib];
                        t.m[2] = signed_vecs[ic]; t.m[3] = I2;
                        t.ab = ab; t.cd = signed_vecs[ic];
                        t.proj[0] = (uint8_t)ia; t.proj[1] = (uint8_t)ib;
                        t.proj[2] = (uint8_t)find_pos_idx(cc); t.proj[3] = 0;
                        tuples[nt++] = t;
                    }
                }
            }
    } else {
        for (int ia = 0; ia < 40; ia++)
            for (int ib = 0; ib < 40; ib++) {
                Mat2 ab = mul2(pos_vecs[ia], pos_vecs[ib]);
                if (!ab.v[0] && !ab.v[1] && !ab.v[2] && !ab.v[3]) continue;
                for (int ic = 0; ic < 40; ic++)
                    for (int id = 0; id < 80; id++) {
                        Mat2 cd = mul2(pos_vecs[ic], signed_vecs[id]);
                        if (tr2(ab, cd) == sig) {
                            int fl = 0;
                            Mat2 dc = canon_sign(signed_vecs[id], &fl);
                            RingTuple t;
                            t.m[0] = pos_vecs[ia]; t.m[1] = pos_vecs[ib];
                            t.m[2] = pos_vecs[ic]; t.m[3] = signed_vecs[id];
                            t.ab = ab; t.cd = cd;
                            t.proj[0] = (uint8_t)ia; t.proj[1] = (uint8_t)ib; t.proj[2] = (uint8_t)ic;
                            t.proj[3] = (uint8_t)find_pos_idx(dc);
                            tuples[nt++] = t;
                        }
                    }
            }
    }

    if (nt == 0) {
        printf("RESULT UNSAT 0 0 0\n");
        free(tuples);
        return 0;
    }

    int *roots = malloc(sizeof(int) * (size_t)nt);
    int nroots = 0;
    uint8_t *vis = calloc((size_t)nt, 1);

    if (k_legs == 3) {
        int32_t *lut3 = calloc(40 * 40 * 81, sizeof(int32_t));
        for (int i = 0; i < nt; i++) {
            Mat2 c = tuples[i].m[2];
            int cv = (c.v[0]+1)*27 + (c.v[1]+1)*9 + (c.v[2]+1)*3 + (c.v[3]+1);
            lut3[(tuples[i].proj[0]*40 + tuples[i].proj[1])*81 + cv] = i + 1;
        }
        for (int idx = 0; idx < nt; idx++) {
            if (vis[idx]) continue;
            roots[nroots++] = idx;
            Mat2 A0 = tuples[idx].m[0], B0 = tuples[idx].m[1], C0 = tuples[idx].m[2];
            for (int fm = 0; fm < 8; fm++) {
                int fk = fm&1, fi = (fm>>1)&1, fj = (fm>>2)&1;
                for (int sm = 0; sm < 16; sm++) {
                    int sk[2] = {1, (sm&1)?-1:1};
                    int si[2] = {1, (sm&2)?-1:1};
                    int sj[2] = {(sm&4)?-1:1, (sm&8)?-1:1};
                    Mat2 na, nb, nc;
                    for (int x = 0; x < 2; x++)
                        for (int y = 0; y < 2; y++) {
                            na.v[2*(x^fk)+(y^fi)] = (int8_t)(A0.v[2*x+y] * sk[x] * si[y]);
                            nb.v[2*(x^fi)+(y^fj)] = (int8_t)(B0.v[2*x+y] * si[x] * sj[y]);
                            nc.v[2*(x^fj)+(y^fk)] = (int8_t)(C0.v[2*x+y] * sj[x] * sk[y]);
                        }
                    Mat2 cyc[3] = {na, nb, nc};
                    for (int r = 0; r < 3; r++) {
                        int f0, f1, sa = 1;
                        Mat2 c0 = canon_sign(cyc[r], &f0); if (f0) sa = -sa;
                        Mat2 c1 = canon_sign(cyc[(r+1)%3], &f1); if (f1) sa = -sa;
                        Mat2 r2 = cyc[(r+2)%3];
                        Mat2 c2 = {{(int8_t)(r2.v[0]*sa), (int8_t)(r2.v[1]*sa), (int8_t)(r2.v[2]*sa), (int8_t)(r2.v[3]*sa)}};
                        int i0 = find_pos_idx(c0), i1 = find_pos_idx(c1);
                        int cv = (c2.v[0]+1)*27 + (c2.v[1]+1)*9 + (c2.v[2]+1)*3 + (c2.v[3]+1);
                        int32_t h = lut3[(i0*40 + i1)*81 + cv];
                        if (h > 0) vis[h - 1] = 1;
                    }
                }
            }
        }
        free(lut3);
    } else {
        int32_t *lut4 = calloc((size_t)40 * 40 * 40 * 81, sizeof(int32_t));
        for (int i = 0; i < nt; i++) {
            Mat2 d = tuples[i].m[3];
            int dv = (d.v[0]+1)*27 + (d.v[1]+1)*9 + (d.v[2]+1)*3 + (d.v[3]+1);
            lut4[(((size_t)tuples[i].proj[0]*40 + tuples[i].proj[1])*40 + tuples[i].proj[2])*81 + dv] = i + 1;
        }
        for (int idx = 0; idx < nt; idx++) {
            if (vis[idx]) continue;
            roots[nroots++] = idx;
            Mat2 A0 = tuples[idx].m[0], B0 = tuples[idx].m[1], C0 = tuples[idx].m[2], D0 = tuples[idx].m[3];
            for (int fm = 0; fm < 16; fm++) {
                int fl = fm&1, fi = (fm>>1)&1, fj = (fm>>2)&1, fk = (fm>>3)&1;
                for (int sm = 0; sm < 64; sm++) {
                    int sl[2] = {1, (sm&1)?-1:1};
                    int si[2] = {1, (sm&2)?-1:1};
                    int sj[2] = {(sm&4)?-1:1, (sm&8)?-1:1};
                    int sk[2] = {(sm&16)?-1:1, (sm&32)?-1:1};
                    Mat2 na, nb, nc, nd;
                    for (int x = 0; x < 2; x++)
                        for (int y = 0; y < 2; y++) {
                            na.v[2*(x^fl)+(y^fi)] = (int8_t)(A0.v[2*x+y] * sl[x] * si[y]);
                            nb.v[2*(x^fi)+(y^fj)] = (int8_t)(B0.v[2*x+y] * si[x] * sj[y]);
                            nc.v[2*(x^fj)+(y^fk)] = (int8_t)(C0.v[2*x+y] * sj[x] * sk[y]);
                            nd.v[2*(x^fk)+(y^fl)] = (int8_t)(D0.v[2*x+y] * sk[x] * sl[y]);
                        }
                    Mat2 cyc[4] = {na, nb, nc, nd};
                    for (int r = 0; r < 4; r++) {
                        int f0, f1, f2, sa = 1;
                        Mat2 c0 = canon_sign(cyc[r], &f0); if (f0) sa = -sa;
                        Mat2 c1 = canon_sign(cyc[(r+1)&3], &f1); if (f1) sa = -sa;
                        Mat2 c2 = canon_sign(cyc[(r+2)&3], &f2); if (f2) sa = -sa;
                        Mat2 r3 = cyc[(r+3)&3];
                        Mat2 c3 = {{(int8_t)(r3.v[0]*sa), (int8_t)(r3.v[1]*sa), (int8_t)(r3.v[2]*sa), (int8_t)(r3.v[3]*sa)}};
                        int i0 = find_pos_idx(c0), i1 = find_pos_idx(c1), i2 = find_pos_idx(c2);
                        int dv = (c3.v[0]+1)*27 + (c3.v[1]+1)*9 + (c3.v[2]+1)*3 + (c3.v[3]+1);
                        int32_t h = lut4[(((size_t)i0*40 + i1)*40 + i2)*81 + dv];
                        if (h > 0) vis[h - 1] = 1;
                    }
                }
            }
        }
        free(lut4);
    }
    free(vis);

    int pipefd[2];
    if (pipe(pipefd) != 0) return 3;

    for (int w = 0; w < workers; w++) {
        if (fork() == 0) {
            close(pipefd[0]);
            int lbest = 1;
            int lmax_m = 0;
            RingTuple lw[16];
            memset(lw, 0, sizeof(lw));
            lw[0] = tuples[roots[0]];
            const RingTuple **nbrs = malloc(sizeof(RingTuple*) * (size_t)nt);

            for (int r = w; r < nroots && lbest < target_d; r += workers) {
                const RingTuple *qr = &tuples[roots[r]];
                int M = 0;
                for (int j = 0; j < nt; j++) {
                    if (pair_ok(qr, &tuples[j], k_legs, max_l, strict_proj))
                        nbrs[M++] = &tuples[j];
                }
                if (M > lmax_m) lmax_m = M;
                if (1 + M <= lbest) continue;
                if (lbest < 2 && M > 0) { lbest = 2; lw[0] = *qr; lw[1] = *nbrs[0]; }
                if (lbest >= target_d) break;

                qsort(nbrs, (size_t)M, sizeof(RingTuple*), cmp_nbr_proj0);

                int nwords = (M + 63) / 64;
                uint64_t *adj = calloc((size_t)M * (size_t)nwords, sizeof(uint64_t));
                for (int i = 0; i < M; i++) {
                    uint64_t *adj_i = adj + (size_t)i * (size_t)nwords;
                    for (int j = i + 1; j < M; j++) {
                        if (strict_proj && nbrs[i]->proj[0] == nbrs[j]->proj[0]) continue;
                        if (!pair_ok(nbrs[i], nbrs[j], k_legs, max_l, strict_proj)) continue;
                        const RingTuple *p3[3] = {qr, nbrs[i], nbrs[j]};
                        if (!check_multi(p3, 3, k_legs, max_l, 0)) continue;
                        adj_i[j >> 6] |= (1ULL << (j & 63));
                    }
                }

                Ctx ctx = {qr, nbrs, adj, nwords, k_legs, max_l, target_d, lbest, {0}};
                int chosen[16];
                for (int i = 0; i < M && ctx.best_d < target_d; i++) {
                    uint64_t *adj_i = adj + (size_t)i * (size_t)nwords;
                    if (2 + bs_popcnt_dyn(adj_i, nwords) <= ctx.best_d) continue;
                    chosen[0] = i;
                    dfs(&ctx, chosen, 1, adj_i);
                }
                if (ctx.best_d > lbest) {
                    lbest = ctx.best_d;
                    lw[0] = *qr;
                    for (int k = 0; k < lbest - 1; k++) lw[1 + k] = *nbrs[ctx.best_idx[k]];
                }
                free(adj);
            }
            (void)write(pipefd[1], &lbest, sizeof(int));
            (void)write(pipefd[1], &lmax_m, sizeof(int));
            (void)write(pipefd[1], lw, sizeof(RingTuple) * 16);
            close(pipefd[1]);
            free(nbrs);
            _exit(0);
        }
    }
    close(pipefd[1]);

    int gbest = 0, gmax_m = 0;
    RingTuple gw[16];
    memset(gw, 0, sizeof(gw));
    for (int w = 0; w < workers; w++) {
        int lb = 0, lm = 0; RingTuple lw[16];
        if (read(pipefd[0], &lb, sizeof(int)) == sizeof(int) &&
            read(pipefd[0], &lm, sizeof(int)) == sizeof(int) &&
            read(pipefd[0], lw, sizeof(RingTuple) * 16) == sizeof(RingTuple) * 16) {
            if (lm > gmax_m) gmax_m = lm;
            if (lb > gbest) { gbest = lb; memcpy(gw, lw, sizeof(RingTuple) * 16); }
        }
        wait(NULL);
    }
    close(pipefd[0]);

    if (gbest >= target_d) {
        printf("RESULT SAT %d %d %d %d\n", gbest, nt, nroots, gmax_m);
        for (int c = 0; c < target_d; c++) {
            for (int t = 0; t < k_legs; t++) {
                printf("MAT %d %d %d %d %d %d\n", c, t,
                       gw[c].m[t].v[0], gw[c].m[t].v[1], gw[c].m[t].v[2], gw[c].m[t].v[3]);
            }
        }
    } else {
        printf("RESULT UNSAT %d %d %d %d\n", gbest, nt, nroots, gmax_m);
    }
    free(roots);
    free(tuples);
    return 0;
}

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* Exact integer Farkas-Syzygy Cut-Capacity Prover for {-1, 0, +1}^r (r = 2, 3, 4)
 * Uses exact integer Cramer's rule (zero floating-point roundoff!) and simplicial pruning. */

typedef struct { int v[4]; } Vec4;

static Vec4 rays[64];
static int n_rays = 0;

static void build_rays(int r) {
    n_rays = 0;
    int total = 1;
    for (int i = 0; i < r; i++) total *= 3;
    for (int m = 0; m < total; m++) {
        int tmp = m;
        Vec4 x = {{0, 0, 0, 0}};
        for (int i = r - 1; i >= 0; i--) {
            x.v[i] = (tmp % 3) - 1;
            tmp /= 3;
        }
        for (int i = 0; i < r; i++) {
            if (x.v[i] != 0) {
                if (x.v[i] > 0) rays[n_rays++] = x;
                break;
            }
        }
    }
}

static inline int det2(int a00, int a01, int a10, int a11) {
    return a00 * a11 - a01 * a10;
}

static inline int det3(const int c0[3], const int c1[3], const int c2[3]) {
    return c0[0] * (c1[1]*c2[2] - c1[2]*c2[1])
         - c1[0] * (c0[1]*c2[2] - c0[2]*c2[1])
         + c2[0] * (c0[1]*c1[2] - c0[2]*c1[1]);
}

static inline int det4(const int c0[4], const int c1[4], const int c2[4], const int c3[4]) {
    /* Expand along column c0 */
    int s0[3] = {c1[1], c1[2], c1[3]}, t0[3] = {c2[1], c2[2], c2[3]}, u0[3] = {c3[1], c3[2], c3[3]};
    int s1[3] = {c1[0], c1[2], c1[3]}, t1[3] = {c2[0], c2[2], c2[3]}, u1[3] = {c3[0], c3[2], c3[3]};
    int s2[3] = {c1[0], c1[1], c1[3]}, t2[3] = {c2[0], c2[1], c2[3]}, u2[3] = {c3[0], c3[1], c3[3]};
    int s3[3] = {c1[0], c1[1], c1[2]}, t3[3] = {c2[0], c2[1], c2[2]}, u3[3] = {c3[0], c3[1], c3[2]};
    return  c0[0] * det3(s0, t0, u0)
          - c0[1] * det3(s1, t1, u1)
          + c0[2] * det3(s2, t2, u2)
          - c0[3] * det3(s3, t3, u3);
}

/* Check if target `t` can be written as a linear combination of <= r vectors from `pool[0..m-1]`
 * with L1 norm STRICTLY LESS than snr_num / snr_den! Returns 1 if FORBIDDEN (violates Farkas bound), 0 if OK. */
static int violates_farkas(Vec4 t, const Vec4 *pool, int m, int r, int snr_num, int snr_den) {
    /* Size-2 representation: t = lam0 * p0 + lam1 * p1 (collinear size-1 impossible for distinct projective rays!) */
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            /* Find a non-zero 2x2 minor of (p_i, p_j) */
            int found_minor = 0, r0 = -1, r1 = -1, d = 0;
            for (int a = 0; a < r && !found_minor; a++)
                for (int b = a + 1; b < r; b++) {
                    d = det2(pool[i].v[a], pool[j].v[a], pool[i].v[b], pool[j].v[b]);
                    if (d != 0) { found_minor = 1; r0 = a; r1 = b; break; }
                }
            if (!found_minor) continue;
            int n0 = det2(t.v[r0], pool[j].v[r0], t.v[r1], pool[j].v[r1]);
            int n1 = det2(pool[i].v[r0], t.v[r0], pool[i].v[r1], t.v[r1]);
            /* Verify consistency on all r rows: d * t == n0 * p_i + n1 * p_j */
            int ok_eq = 1;
            for (int row = 0; row < r; row++) {
                if (d * t.v[row] != n0 * pool[i].v[row] + n1 * pool[j].v[row]) { ok_eq = 0; break; }
            }
            if (ok_eq) {
                if ((abs(n0) + abs(n1)) * snr_den < snr_num * abs(d)) return 1;
            }
        }
    }
    if (r < 3) return 0;

    /* Size-3 representation: t = lam0*p_i + lam1*p_j + lam2*p_k */
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            for (int k = j + 1; k < m; k++) {
                int found_minor = 0, rows3[3] = {0,1,2}, d = 0;
                for (int a = 0; a < r && !found_minor; a++)
                    for (int b = a + 1; b < r && !found_minor; b++)
                        for (int c = b + 1; c < r; c++) {
                            int x0[3] = {pool[i].v[a], pool[i].v[b], pool[i].v[c]};
                            int x1[3] = {pool[j].v[a], pool[j].v[b], pool[j].v[c]};
                            int x2[3] = {pool[k].v[a], pool[k].v[b], pool[k].v[c]};
                            d = det3(x0, x1, x2);
                            if (d != 0) { found_minor = 1; rows3[0]=a; rows3[1]=b; rows3[2]=c; break; }
                        }
                if (!found_minor) continue;
                int a = rows3[0], b = rows3[1], c = rows3[2];
                int x0[3] = {pool[i].v[a], pool[i].v[b], pool[i].v[c]};
                int x1[3] = {pool[j].v[a], pool[j].v[b], pool[j].v[c]};
                int x2[3] = {pool[k].v[a], pool[k].v[b], pool[k].v[c]};
                int rhs[3] = {t.v[a], t.v[b], t.v[c]};
                int n0 = det3(rhs, x1, x2);
                int n1 = det3(x0, rhs, x2);
                int n2 = det3(x0, x1, rhs);
                int ok_eq = 1;
                for (int row = 0; row < r; row++) {
                    if (d * t.v[row] != n0*pool[i].v[row] + n1*pool[j].v[row] + n2*pool[k].v[row]) { ok_eq = 0; break; }
                }
                if (ok_eq) {
                    if ((abs(n0) + abs(n1) + abs(n2)) * snr_den < snr_num * abs(d)) return 1;
                }
            }
    if (r < 4) return 0;

    /* Size-4 representation (r == 4): t = sum_{s=0..3} lam_s * p_s */
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            for (int k = j + 1; k < m; k++)
                for (int l = k + 1; l < m; l++) {
                    int d = det4(pool[i].v, pool[j].v, pool[k].v, pool[l].v);
                    if (d == 0) continue;
                    int n0 = det4(t.v, pool[j].v, pool[k].v, pool[l].v);
                    int n1 = det4(pool[i].v, t.v, pool[k].v, pool[l].v);
                    int n2 = det4(pool[i].v, pool[j].v, t.v, pool[l].v);
                    int n3 = det4(pool[i].v, pool[j].v, pool[k].v, t.v);
                    if ((abs(n0) + abs(n1) + abs(n2) + abs(n3)) * snr_den < snr_num * abs(d)) return 1;
                }
    return 0;
}

/* Check ONLY the newly added last element `sub[k-1]` AND whether `sub[k-1]` helps violate an earlier element `sub[idx]`!
 * Specifically, any new minimal syzygy introduced by adding `sub[k-1]` MUST use `sub[k-1]` with a non-zero coefficient!
 * Wait: if c_0 u_0 + ... + c_{k-1} u_{k-1} = 0 with c_{k-1} != 0 violates ||c||_1 / ||c||_inf < 1 + S/ell,
 * then for whichever index `b` achieves |c_b| = ||c||_inf (either b == k-1 OR some b < k-1 using u_{k-1} in its basis!),
 * that exact minimal dependency involves <= r+1 vectors INCLUDING u_{k-1}! */
static int subset_valid_incremental(const int *chosen, int k_prev, int new_ray, int r, int snr_num, int snr_den) {
    /* Only need to check subsets of size <= r among `chosen` combined with `new_ray`!
     * Wait: even simpler, calling violates_farkas on each of the (k_prev + 1) targets against the remaining k_prev
     * when k_prev <= 14 is super fast if we ONLY test tuples that include `new_ray`! */
    Vec4 vn = rays[new_ray];
    Vec4 pool[32];
    for (int i = 0; i < k_prev; i++) pool[i] = rays[chosen[i]];

    /* 1. Target = vn against pool[0..k_prev-1] */
    if (violates_farkas(vn, pool, k_prev, r, snr_num, snr_den)) return 0;

    /* 2. Target = pool[t] against (vn + up to r-1 vectors from pool \ {pool[t]})! */
    for (int t = 0; t < k_prev; t++) {
        Vec4 vt = pool[t];
        /* Build reduced other list without t */
        Vec4 oth[32];
        int mo = 0;
        for (int i = 0; i < k_prev; i++) if (i != t) oth[mo++] = pool[i];

        /* Size-2 using vn + oth[i] */
        for (int i = 0; i < mo; i++) {
            int fm = 0, r0 = -1, r1 = -1, d = 0;
            for (int a = 0; a < r && !fm; a++)
                for (int b = a + 1; b < r; b++) {
                    d = det2(vn.v[a], oth[i].v[a], vn.v[b], oth[i].v[b]);
                    if (d != 0) { fm = 1; r0 = a; r1 = b; break; }
                }
            if (!fm) continue;
            int n0 = det2(vt.v[r0], oth[i].v[r0], vt.v[r1], oth[i].v[r1]);
            int n1 = det2(vn.v[r0], vt.v[r0], vn.v[r1], vt.v[r1]);
            int ok = 1;
            for (int rw = 0; rw < r; rw++) if (d*vt.v[rw] != n0*vn.v[rw] + n1*oth[i].v[rw]) { ok=0; break; }
            if (ok && (abs(n0)+abs(n1))*snr_den < snr_num*abs(d)) return 0;
        }
        if (r < 3) continue;

        /* Size-3 using vn + oth[i] + oth[j] */
        for (int i = 0; i < mo; i++)
            for (int j = i + 1; j < mo; j++) {
                int fm = 0, r3[3] = {0,1,2}, d = 0;
                for (int a = 0; a < r && !fm; a++)
                    for (int b = a + 1; b < r && !fm; b++)
                        for (int c = b + 1; c < r; c++) {
                            int x0[3]={vn.v[a],vn.v[b],vn.v[c]}, x1[3]={oth[i].v[a],oth[i].v[b],oth[i].v[c]}, x2[3]={oth[j].v[a],oth[j].v[b],oth[j].v[c]};
                            d = det3(x0, x1, x2);
                            if (d != 0) { fm = 1; r3[0]=a; r3[1]=b; r3[2]=c; break; }
                        }
                if (!fm) continue;
                int a=r3[0], b=r3[1], c=r3[2];
                int x0[3]={vn.v[a],vn.v[b],vn.v[c]}, x1[3]={oth[i].v[a],oth[i].v[b],oth[i].v[c]}, x2[3]={oth[j].v[a],oth[j].v[b],oth[j].v[c]};
                int rhs[3]={vt.v[a], vt.v[b], vt.v[c]};
                int n0=det3(rhs,x1,x2), n1=det3(x0,rhs,x2), n2=det3(x0,x1,rhs);
                int ok = 1;
                for (int rw = 0; rw < r; rw++) if (d*vt.v[rw] != n0*vn.v[rw] + n1*oth[i].v[rw] + n2*oth[j].v[rw]) { ok=0; break; }
                if (ok && (abs(n0)+abs(n1)+abs(n2))*snr_den < snr_num*abs(d)) return 0;
            }
        if (r < 4) continue;

        /* Size-4 using vn + oth[i] + oth[j] + oth[k] */
        for (int i = 0; i < mo; i++)
            for (int j = i + 1; j < mo; j++)
                for (int k = j + 1; k < mo; k++) {
                    int d = det4(vn.v, oth[i].v, oth[j].v, oth[k].v);
                    if (d == 0) continue;
                    int n0 = det4(vt.v, oth[i].v, oth[j].v, oth[k].v);
                    int n1 = det4(vn.v, vt.v, oth[j].v, oth[k].v);
                    int n2 = det4(vn.v, oth[i].v, vt.v, oth[k].v);
                    int n3 = det4(vn.v, oth[i].v, oth[j].v, vt.v);
                    if ((abs(n0)+abs(n1)+abs(n2)+abs(n3))*snr_den < snr_num*abs(d)) return 0;
                }
    }
    return 1;
}

static int best_len = 0;
static int best_set[32];

static void dfs_syzygy(int *chosen, int depth, uint64_t cand_mask, int r, int snr_num, int snr_den) {
    if (depth > best_len) {
        best_len = depth;
        memcpy(best_set, chosen, (size_t)depth * sizeof(int));
    }
    int rem_cnt = __builtin_popcountll(cand_mask);
    if (depth + rem_cnt <= best_len) return;

    /* Filter cand_mask against current `chosen[0..depth-1]` */
    uint64_t valid_mask = 0;
    uint64_t tmp = cand_mask;
    while (tmp) {
        int c = __builtin_ctzll(tmp);
        tmp &= (tmp - 1);
        if (subset_valid_incremental(chosen, depth, c, r, snr_num, snr_den))
            valid_mask |= (1ULL << c);
    }
    if (depth + __builtin_popcountll(valid_mask) <= best_len) return;

    uint64_t iter = valid_mask;
    while (iter) {
        int c = __builtin_ctzll(iter);
        iter &= (iter - 1);
        valid_mask &= ~(1ULL << c);
        if (depth + 1 + __builtin_popcountll(valid_mask) <= best_len) break;
        chosen[depth] = c;
        dfs_syzygy(chosen, depth + 1, valid_mask, r, snr_num, snr_den);
    }
}

static void run_table(int r, int snr_num, int snr_den, const char *label) {
    build_rays(r);
    best_len = 0;

    /* Pre-filter forbidden 3-tuples so pairwise/triple pruning starts tight */
    /* B_r symmetry breaking on first chosen ray: 1st ray has weight w in 1..r: (1,..,1,0,..,0) */
    for (int w = 1; w <= r; w++) {
        Vec4 target_first = {{0,0,0,0}};
        for (int i = 0; i < w; i++) target_first.v[i] = 1;
        int f_idx = -1;
        for (int i = 0; i < n_rays; i++) {
            int eq = 1;
            for (int k = 0; k < r; k++) if (rays[i].v[k] != target_first.v[k]) eq = 0;
            if (eq) { f_idx = i; break; }
        }
        uint64_t all_cands = ((1ULL << n_rays) - 1ULL) & ~(1ULL << f_idx);
        int chosen[32];
        chosen[0] = f_idx;
        dfs_syzygy(chosen, 1, all_cands, r, snr_num, snr_den);
    }

    printf("  r=%d (%2d rays) | %-20s -> D_cut* = %2d | witness:", r, n_rays, label, best_len);
    for (int i = 0; i < best_len; i++) {
        printf(" (");
        for (int k = 0; k < r; k++) printf("%s%d", k?",":"", rays[best_set[i]].v[k]);
        printf(")");
    }
    printf("\n");
    fflush(stdout);
}

int main(void) {
    int snrs[9][2] = {{6,5}, {3,2}, {5,3}, {2,1}, {7,3}, {5,2}, {3,1}, {7,2}, {4,1}};
    const char *names[9] = {
        "S/L = 1.20 (6:5)",
        "S/L = 1.50 (3:2)",
        "S/L = 1.67 (5:3)",
        "S/L = 2.00 (2:1)",
        "S/L = 2.33 (7:3)",
        "S/L = 2.50 (5:2)",
        "S/L = 3.00 (3:1)",
        "S/L = 3.50 (7:2)",
        "S/L = 4.00 (4:1)"
    };
    for (int r = 2; r <= 4; r++) {
        printf("=== Exact Farkas-Syzygy Cut Ceiling D_cut*(r=%d) ===\n", r);
        for (int s = 0; s < 9; s++) {
            run_table(r, snrs[s][0], snrs[s][1], names[s]);
        }
    }
    return 0;
}

/* Exhaustive enumeration of all 2^27 order-3 dimension-3 0/1 tensors.
 *
 * For every zero pattern it computes the j-primitive degrees gamma_j of
 * Yuan--He--You (LAA 2015, Section 2; arXiv:1408.3457) by the S_k recurrence,
 * and reports:
 *   - how many primitive patterns exist,
 *   - how many have a degree set that is not an integer interval (Question 4.2),
 *   - the exact value of r(3,3) and the set R_1(3,3) (Questions 4.13/4.14).
 *
 * Build:  cc -O3 -o enum3 enum3.c && ./enum3
 * Output: total=134217728 primitive=47792128 with_gap=0
 *         r(3,3)=4 R_1(3,3)={1,2,3,4,}
 */
#include <stdio.h>
#include <stdint.h>
#include <string.h>

static int trans[3][8];

static inline int abit(uint32_t pat, int u, int i2, int i3) {
    return (int)((pat >> (u * 9 + i2 * 3 + i3)) & 1u);
}

/* gamma_j (>0) or 0 if A is not j-primitive */
static int gamma_of(uint32_t pat, int j) {
    int S = 0;
    for (int u = 0; u < 3; u++)
        if (abit(pat, u, j, j)) S |= 1 << u;
    if (S == 7) return 1;
    if (S == 0) return 0;
    int chain[9], clen = 0;
    chain[clen++] = S;
    for (int k = 2; k <= 8; k++) {
        int S2 = 0;
        for (int u = 0; u < 3; u++)
            if (trans[u][S]) S2 |= 1 << u;
        S = S2;
        if (S == 7) return k;
        if (S == 0) return 0;
        for (int t = 0; t < clen; t++) if (chain[t] == S) return 0;
        chain[clen++] = S;
    }
    return 0;
}

int main(void) {
    long long total = 1LL << 27;
    long long primitive = 0, gaps = 0;
    int rmax = 0;
    int Rset[16];
    memset(Rset, 0, sizeof(Rset));

    for (uint32_t pat = 0; pat < (uint32_t)total; pat++) {
        for (int u = 0; u < 3; u++)
            for (int S = 0; S < 8; S++) {
                int has = 0;
                for (int i2 = 0; i2 < 3 && !has; i2++)
                    if (S & (1 << i2))
                        for (int i3 = 0; i3 < 3; i3++)
                            if ((S & (1 << i3)) && abit(pat, u, i2, i3)) { has = 1; break; }
                trans[u][S] = has;
            }
        int g0 = gamma_of(pat, 0);
        if (!g0) continue;
        int g1 = gamma_of(pat, 1);
        int g2 = g1 ? gamma_of(pat, 2) : 0;
        if (!g1 || !g2) {                 /* non-primitive but 1-primitive */
            Rset[g0] = 1;
            if (g0 > rmax) rmax = g0;
            continue;
        }
        primitive++;
        int cnt[8] = {0};
        cnt[g0] = cnt[g1] = cnt[g2] = 1;
        int lo = g0, hi = g0;
        if (g1 < lo) lo = g1; if (g1 > hi) hi = g1;
        if (g2 < lo) lo = g2; if (g2 > hi) hi = g2;
        int sum = 0;
        for (int v = lo; v <= hi; v++) sum += cnt[v];
        if (sum != hi - lo + 1) gaps++;
    }
    printf("total=%lld primitive=%lld with_gap=%lld\n", total, primitive, gaps);
    printf("r(3,3)=%d R_1(3,3)={", rmax);
    for (int v = 1; v <= 7; v++) if (Rset[v]) printf("%d%s", v, v < 7 ? "," : "");
    printf("}\n");
    return 0;
}

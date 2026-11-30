/* Minimality at n = 4: exhaustive check that no order-3 dimension-4 tensor with
 * at most 6 nonzero entries has a non-interval set of j-primitive degrees.
 *
 * All C(64,k) zero patterns for k = 1..6 are enumerated: 83,278,000 in total.
 * Together with the 7-entry witness in verify.py this shows that 7 is the
 * smallest number of nonzero entries of a counterexample in dimension 4.
 *
 * Build:  cc -O3 -o min6 min6.c && ./min6
 * Output: k=1..6 "gap examples=0", tested=83278000
 */
#include <stdio.h>
#include <stdint.h>
#include <string.h>

static int pairset[16];
static int pmask[4];
static int trans[4][16];

static int gamma_of(int j) {
    int S = 0;
    for (int u = 0; u < 4; u++) if ((pmask[u] >> (j * 4 + j)) & 1) S |= 1 << u;
    if (S == 15) return 1;
    if (S == 0) return 0;
    int chain[16], clen = 0;
    chain[clen++] = S;
    for (int k = 2; k <= 16; k++) {
        int S2 = 0;
        for (int u = 0; u < 4; u++) if (trans[u][S]) S2 |= 1 << u;
        S = S2;
        if (S == 15) return k;
        if (S == 0) return 0;
        for (int t = 0; t < clen; t++) if (chain[t] == S) return 0;
        chain[clen++] = S;
    }
    return 0;
}

static int has_gap(int *g) {
    int cnt[32]; memset(cnt, 0, sizeof(cnt));
    int lo = g[0], hi = g[0];
    for (int j = 0; j < 4; j++) { cnt[g[j]] = 1; if (g[j] < lo) lo = g[j]; if (g[j] > hi) hi = g[j]; }
    int sum = 0; for (int v = lo; v <= hi; v++) sum += cnt[v];
    return sum != hi - lo + 1;
}

static int eval(uint64_t sub, int *g) {
    memset(pmask, 0, sizeof(pmask));
    for (int b = 0; b < 64; b++) if ((sub >> b) & 1ULL) {
        int u = b / 16, r = (b / 4) % 4, c = b % 4;
        pmask[u] |= 1 << (r * 4 + c);
    }
    for (int u = 0; u < 4; u++) for (int S = 0; S < 16; S++) trans[u][S] = (pmask[u] & pairset[S]) != 0;
    for (int j = 0; j < 4; j++) { g[j] = gamma_of(j); if (!g[j]) return 0; }
    return has_gap(g);
}

int main(void) {
    for (int S = 0; S < 16; S++) {
        int m = 0;
        for (int r = 0; r < 4; r++) if (S & (1 << r))
            for (int c = 0; c < 4; c++) if (S & (1 << c)) m |= 1 << (r * 4 + c);
        pairset[S] = m;
    }
    int g[4];
    long long tested = 0;
    for (int k = 1; k <= 6; k++) {
        int idx[6];
        for (int i = 0; i < k; i++) idx[i] = i;
        long long found = 0;
        while (1) {
            uint64_t sub = 0;
            for (int i = 0; i < k; i++) sub |= 1ULL << idx[i];
            tested++;
            if (eval(sub, g)) found++;
            int p = k - 1;
            while (p >= 0 && idx[p] == 64 - k + p) p--;
            if (p < 0) break;
            idx[p]++;
            for (int i = p + 1; i < k; i++) idx[i] = idx[i - 1] + 1;
        }
        printf("k=%d done, gap examples=%lld\n", k, found);
    }
    printf("tested=%lld\n", tested);
    return 0;
}

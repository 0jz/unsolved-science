/* Exhaustive distinct-denominator odd greedy sweep over a denominator range.
   Build: gcc -O3 -I/opt/homebrew/include -o odd_fast odd_fast.c -L/opt/homebrew/lib -lgmp

   The literal algorithm picks the smallest unused odd n with 1/n <= r.  The
   submission proves the chosen denominators strictly increase.  Hence the
   used-set is equivalent to starting the scan at max(ceil(1/r) rounded up to
   odd, previous_n + 2), which this program uses; no denominator is ever
   compared against a truncated value.

   Usage:
     ./odd_fast LO HI out.json      sweep odd b in [LO,HI]
     ./odd_fast --one a b           one fraction
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>

#define MAXTERMS 200

static int greedy_fast(unsigned long a0, unsigned long b0, unsigned long *steps_out,
                       unsigned long *maxbits_out, unsigned long *nlist, int *nlist_len) {
    mpz_t a, b, a2, b2, g, n, prev;
    mpz_inits(a, b, a2, b2, g, n, prev, NULL);
    mpz_set_ui(a, a0); mpz_set_ui(b, b0);
    int steps = 0;
    unsigned long maxbits = 0;
    while (mpz_sgn(a) != 0 && steps < MAXTERMS) {
        mpz_cdiv_q(n, b, a);                 /* ceil(b/a) = ceil(1/r) */
        if (mpz_even_p(n)) mpz_add_ui(n, n, 1);
        if (mpz_sgn(prev) != 0 && mpz_cmp(n, prev) <= 0) mpz_add_ui(n, prev, 2);
        if (nlist && nlist_len && *nlist_len < MAXTERMS) {
            if (mpz_fits_ulong_p(n)) nlist[(*nlist_len)++] = mpz_get_ui(n);
            else nlist[(*nlist_len)++] = 0;   /* denominator above 2^64 */
        }
        mpz_set(prev, n);
        mpz_mul(a2, a, n); mpz_sub(a2, a2, b);
        mpz_mul(b2, b, n);
        steps++;
        if (mpz_sgn(a2) == 0) break;
        mpz_gcd(g, a2, b2);
        mpz_divexact(a, a2, g);
        mpz_divexact(b, b2, g);
        unsigned long bits = mpz_sizeinbase(a, 2) + mpz_sizeinbase(b, 2);
        if (bits > maxbits) maxbits = bits;
    }
    *steps_out = steps; *maxbits_out = maxbits;
    int done = mpz_sgn(a) == 0 || steps < MAXTERMS;
    mpz_clears(a, b, a2, b2, g, n, prev, NULL);
    return done;
}

static unsigned long gcd_ul(unsigned long x, unsigned long y) {
    while (y) { unsigned long t = x % y; x = y; y = t; }
    return x;
}

int main(int argc, char **argv) {
    if (argc >= 4 && strcmp(argv[1], "--one") == 0) {
        unsigned long a = strtoul(argv[2], 0, 10), b = strtoul(argv[3], 0, 10);
        unsigned long nlist[MAXTERMS]; int nl = 0;
        unsigned long steps = 0, maxbits = 0;
        int ok = greedy_fast(a, b, &steps, &maxbits, nlist, &nl);
        printf("{\"a\": %lu, \"b\": %lu, \"terminates\": %s, \"steps\": %lu, \"max_bits\": %lu, \"unit_denominators\": [", a, b, ok ? "true" : "false", steps, maxbits);
        for (int i = 0; i < nl; i++) printf("%s%lu", i ? ", " : "", nlist[i]);
        printf("]}\n");
        return ok ? 0 : 1;
    }
    if (argc < 4) { fprintf(stderr, "usage: %s LO HI out.json\n", argv[0]); return 2; }
    unsigned long lo = strtoul(argv[1], 0, 10), hi = strtoul(argv[2], 0, 10);
    const char *out = argv[3];
    if (lo < 3) lo = 3;
    if ((lo & 1) == 0) lo++;
    unsigned long *hist = calloc(MAXTERMS + 1, sizeof(unsigned long));
    int nrec = 0;
    unsigned long recL[MAXTERMS], recA[MAXTERMS], recB[MAXTERMS];
    unsigned long count = 0, maxlen = 0, maxa = 0, maxb = 0, maxbits = 0, mba = 0, mbb = 0;
    for (unsigned long b = lo; b <= hi; b += 2) {
        for (unsigned long a = 1; a < b; a++) {
            if (gcd_ul(a, b) != 1) continue;
            unsigned long steps = 0, mb = 0;
            if (!greedy_fast(a, b, &steps, &mb, NULL, NULL)) {
                fprintf(stderr, "NONTERM %lu/%lu\n", a, b);
                return 1;
            }
            count++;
            if (steps <= MAXTERMS) hist[steps]++;
            if (steps > maxlen) {
                maxlen = steps; maxa = a; maxb = b;
                if (steps <= MAXTERMS && nrec < MAXTERMS) {
                    recL[nrec] = steps; recA[nrec] = a; recB[nrec] = b; nrec++;
                }
            }
            if (mb > maxbits) { maxbits = mb; mba = a; mbb = b; }
        }
    }
    FILE *f = fopen(out, "w");
    if (!f) { perror(out); return 1; }
    fprintf(f, "{\"lo\": %lu, \"hi\": %lu, \"fractions\": %lu, \"max_length\": %lu, \"argmax\": [%lu, %lu], \"max_bits\": %lu, \"argmax_bits\": [%lu, %lu], \"length_histogram\": [", lo, hi, count, maxlen, maxa, maxb, maxbits, mba, mbb);
    int first = 1;
    for (int i = 1; i <= MAXTERMS; i++) if (hist[i]) { fprintf(f, "%s[%d, %lu]", first ? "" : ", ", i, hist[i]); first = 0; }
    fprintf(f, "], \"records\": [");
    for (int i = 0; i < nrec; i++) fprintf(f, "%s{\"length\": %lu, \"a\": %lu, \"b\": %lu}", i ? ", " : "", recL[i], recA[i], recB[i]);
    fprintf(f, "]}\n");
    fclose(f);
    fprintf(stderr, "lo=%lu hi=%lu fractions=%lu maxlen=%lu at %lu/%lu maxbits=%lu at %lu/%lu\n", lo, hi, count, maxlen, maxa, maxb, maxbits, mba, mbb);
    return 0;
}

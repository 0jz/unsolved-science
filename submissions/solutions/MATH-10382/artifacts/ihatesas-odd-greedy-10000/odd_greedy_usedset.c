/* Literal used-set reference for the distinct-denominator odd greedy sweep.
   Build: gcc -O3 -o odd_sweep odd_greedy_usedset.c -lgmp
   Usage: ./odd_sweep B out.json    (sweep all reduced a/b with odd b <= B)
          ./odd_sweep --one a b

   This program follows the definition literally: it keeps every chosen
   denominator in a set and, when the natural candidate is already used,
   advances by 2 to the next unused odd denominator.  It does not use the
   proved monotone rule.  Its b <= 999 length histogram is identical to the
   fast sweep's (see odd_greedy_fast_999.json and odd_greedy_usedset_999.json).
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>

#define MAXLEN 1000

/* Distinct odd greedy: repeatedly subtract the largest unit fraction 1/n with n odd
   that is <= the current remainder and whose denominator has not been used. */
static int greedy(unsigned long a0, unsigned long b0, unsigned long *steps_out,
                  unsigned long *maxbits_out, unsigned long *nlist, int *nlist_len) {
    mpz_t a, b, a2, b2, g, n;
    mpz_inits(a, b, a2, b2, g, n, NULL);
    mpz_set_ui(a, a0); mpz_set_ui(b, b0);
    mpz_t used[MAXLEN];
    for (int i = 0; i < MAXLEN; i++) mpz_init(used[i]);
    int nu = 0, steps = 0;
    unsigned long maxbits = 0;
    while (mpz_sgn(a) != 0 && steps < MAXLEN) {
        mpz_cdiv_q(n, b, a);                 /* ceil(b/a) */
        if (mpz_even_p(n)) mpz_add_ui(n, n, 1);
        for (;;) {
            int ok = 1;
            for (int i = 0; i < nu; i++) if (mpz_cmp(n, used[i]) == 0) { ok = 0; break; }
            if (ok) break;
            mpz_add_ui(n, n, 2);
        }
        if (nu < MAXLEN) mpz_set(used[nu], n);
        nu++;
        if (nlist && nlist_len && *nlist_len < MAXLEN) {
            if (mpz_fits_ulong_p(n)) nlist[(*nlist_len)++] = mpz_get_ui(n);
            else nlist[(*nlist_len)++] = 0;   /* marks a denominator above 2^64 */
        }
        mpz_mul(a2, a, n); mpz_sub(a2, a2, b);
        mpz_mul(b2, b, n);
        steps++;
        if (mpz_sgn(a2) == 0) {
            *steps_out = steps; *maxbits_out = maxbits;
            for (int i = 0; i < MAXLEN; i++) mpz_clear(used[i]);
            mpz_clears(a, b, a2, b2, g, n, NULL);
            return 1;
        }
        mpz_gcd(g, a2, b2);
        mpz_divexact(a, a2, g);
        mpz_divexact(b, b2, g);
        unsigned long bits = mpz_sizeinbase(a, 2) + mpz_sizeinbase(b, 2);
        if (bits > maxbits) maxbits = bits;
    }
    *steps_out = steps; *maxbits_out = maxbits;
    for (int i = 0; i < MAXLEN; i++) mpz_clear(used[i]);
    mpz_clears(a, b, a2, b2, g, n, NULL);
    return mpz_sgn(a) == 0;
}

static unsigned long gcd_ul(unsigned long x, unsigned long y) {
    while (y) { unsigned long t = x % y; x = y; y = t; }
    return x;
}

int main(int argc, char **argv) {
    if (argc >= 4 && strcmp(argv[1], "--one") == 0) {
        unsigned long a = strtoul(argv[2], 0, 10), b = strtoul(argv[3], 0, 10);
        unsigned long nlist[MAXLEN]; int nl = 0;
        unsigned long steps = 0, maxbits = 0;
        int ok = greedy(a, b, &steps, &maxbits, nlist, &nl);
        printf("{\"a\": %lu, \"b\": %lu, \"terminates\": %s, \"steps\": %lu, \"max_bits\": %lu, \"unit_denominators\": [", a, b, ok ? "true" : "false", steps, maxbits);
        for (int i = 0; i < nl; i++) printf("%s%lu", i ? ", " : "", nlist[i]);
        printf("]}\n");
        return ok ? 0 : 1;
    }
    unsigned long B = argc > 1 ? strtoul(argv[1], 0, 10) : 1000;
    const char *out = argc > 2 ? argv[2] : NULL;
    unsigned long *hist = calloc(MAXLEN + 1, sizeof(unsigned long));
    unsigned long *rec_len = calloc(MAXLEN + 1, sizeof(unsigned long));
    unsigned long *rec_a = calloc(MAXLEN + 1, sizeof(unsigned long));
    unsigned long *rec_b = calloc(MAXLEN + 1, sizeof(unsigned long));
    unsigned long count = 0, maxlen = 0, maxa = 0, maxb = 0, maxbits = 0, mba = 0, mbb = 0;
    for (unsigned long b = 3; b <= B; b += 2) {
        for (unsigned long a = 1; a < b; a++) {
            if (gcd_ul(a, b) != 1) continue;
            unsigned long steps = 0, mb = 0;
            if (!greedy(a, b, &steps, &mb, NULL, NULL)) {
                fprintf(stderr, "NONTERM %lu/%lu\n", a, b);
                return 1;
            }
            count++;
            if (steps <= MAXLEN) hist[steps]++;
            if (steps > maxlen) {
                maxlen = steps; maxa = a; maxb = b;
                if (steps <= MAXLEN) { rec_len[steps] = 1; rec_a[steps] = a; rec_b[steps] = b; }
            }
            if (mb > maxbits) { maxbits = mb; mba = a; mbb = b; }
        }
    }
    FILE *f = out ? fopen(out, "w") : stdout;
    fprintf(f, "{\n  \"B\": %lu,\n  \"fractions\": %lu,\n  \"max_length\": %lu,\n  \"argmax\": [%lu, %lu],\n  \"max_bits\": %lu,\n  \"argmax_bits\": [%lu, %lu],\n  \"length_histogram\": [", B, count, maxlen, maxa, maxb, maxbits, mba, mbb);
    int first = 1;
    for (int i = 1; i <= MAXLEN; i++) if (hist[i]) { fprintf(f, "%s[%d, %lu]", first ? "" : ", ", i, hist[i]); first = 0; }
    fprintf(f, "],\n  \"first_record_for_each_new_max\": [");
    first = 1;
    for (int i = 1; i <= MAXLEN; i++) if (rec_len[i]) { fprintf(f, "%s{\"length\": %d, \"a\": %lu, \"b\": %lu}", first ? "" : ", ", i, rec_a[i], rec_b[i]); first = 0; }
    fprintf(f, "]\n}\n");
    if (out) fclose(f);
    fprintf(stderr, "B=%lu fractions=%lu maxlen=%lu at %lu/%lu maxbits=%lu at %lu/%lu\n", B, count, maxlen, maxa, maxb, maxbits, mba, mbb);
    return 0;
}

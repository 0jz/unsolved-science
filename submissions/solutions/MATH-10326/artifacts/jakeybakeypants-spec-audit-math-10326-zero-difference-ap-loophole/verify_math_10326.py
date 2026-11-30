import math

# MATH-10326 audit (stdlib only):
# (1) The statement never requires a non-zero common difference or distinct terms,
#     so with d=0 allowed the conclusion holds for EVERY nonempty set, even convergent ones.
# (2) Finite partial sums of reciprocals cannot separate divergent from convergent sets,
#     so an 'exact_numeric_verifier' on finite data cannot certify the hypothesis.

def has_ap(S, k, allow_zero_diff):
    S = sorted(set(S))
    s = set(S)
    if allow_zero_diff:
        # a, a+0, a+2*0, ... : a constant 'progression' of any length k lying in S
        return len(S) > 0
    for i, a in enumerate(S):
        for b in S[i + 1:]:
            d = b - a
            if all((a + j * d) in s for j in range(k)):
                return True
    return False

print('=== Part 1: zero-difference vacuity ===')
P = [2 ** i for i in range(60)]
rs = sum(1.0 / x for x in P)
print('A = powers of 2: sum of reciprocals = %.15f (CONVERGENT, hypothesis false)' % rs)
print('  nontrivial 3-AP (d>=1) present:', has_ap(P, 3, False))
for k in (3, 10, 1000):
    print('  literal reading (d>=0 allowed): length-%d AP present: %s' % (k, has_ap(P, k, True)))
print('  => literal conclusion holds for every nonempty set; the statement never says d>=1 / distinct terms.')

print()
print('=== Part 2: finite numerics cannot decide divergence ===')

# Convergent, 3-AP-free Stanley set: n>=1 with n-1 having only digits 0/1 in base 3
def stanley(ndig):
    out = [0]
    p = 1
    for _ in range(ndig):
        out = out + [x + p for x in out]
        p *= 3
    return sorted(x + 1 for x in out)

S = stanley(14)
sS = sum(1.0 / x for x in S)
print('3-AP-free set (%d elements, max %d): partial reciprocal sum = %.5f' % (len(S), max(S), sS))
print('  3-AP-free check on first 512 elements:', not has_ap(S[:512], 3, False))

N = 10 ** 6
sieve = bytearray([1]) * (N + 1)
sieve[0] = sieve[1] = 0
for i in range(2, int(N ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = bytearray(len(range(i * i, N + 1, i)))
sp = sum(1.0 / i for i in range(2, N + 1) if sieve[i])
print('Primes <= 10^6 (divergent reciprocal sum, contain arbitrarily long APs by Green-Tao): partial sum = %.5f' % sp)
print('  convergent AP-free set partial sum > divergent set partial sum:', sS > sp)
print('  (primes need ~exp(exp(3 - 0.26)) ~ 5e6+ scale to pass this value; any finite check ranks the two sets wrongly)')
print('Every finite set has a finite reciprocal sum, so a finite-data verifier can never certify the hypothesis.')

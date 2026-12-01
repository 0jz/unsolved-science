import math

N = 2000

# Delta = q * prod(1-q^n)^24 = q * (prod(1-q^n)^3)^8.
# Jacobi: prod(1-q^n)^3 = sum_k (-1)^k (2k+1) q^(k(k+1)/2)  (sparse series)
sparse = []
k = 0
while k * (k + 1) // 2 < N:
    sparse.append((k * (k + 1) // 2, (-1) ** k * (2 * k + 1)))
    k += 1


def mul_sparse(poly):
    out = [0] * N
    for i, c in enumerate(poly):
        if c == 0:
            continue
        for e, s in sparse:
            if i + e >= N:
                break
            out[i + e] += c * s
    return out


poly = [0] * N
poly[0] = 1
for _ in range(8):
    poly = mul_sparse(poly)
# tau(n) = coefficient of q^(n-1)
tau = [0] + poly[:N - 1]  # tau[n], n = 1..N-1
M = N - 1

known = [1, -24, 252, -1472, 4830, -6048, -16744]
assert tau[1:8] == known, tau[1:8]
print('[0] tau(1..7) =', tau[1:8], '(matches known values)')

# primes
sieve = [True] * (M + 1)
sieve[0] = sieve[1] = False
for i in range(2, int(M ** 0.5) + 1):
    if sieve[i]:
        for j in range(i * i, M + 1, i):
            sieve[j] = False
primes = [p for p in range(2, M + 1) if sieve[p]]

# [1] exact integer check of the Ramanujan-Petersson bound for weight 12
# tau(p)^2 <= 4 p^11, zero approximation, pure integer arithmetic.
bound_ok = all(tau[p] ** 2 <= 4 * p ** 11 for p in primes)
print('[1] exact integer check tau(p)^2 <= 4 p^11 for all %d primes p <= %d: %s'
      % (len(primes), M, bound_ok))

# [2] exact Hecke relations and multiplicativity
hecke_ok = all(tau[p * p] == tau[p] ** 2 - p ** 11 for p in primes if p * p <= M)
mult_ok = True
cnt = 0
for m in range(2, M):
    for n in range(m + 1, M // m + 1):
        if math.gcd(m, n) == 1:
            cnt += 1
            if tau[m * n] != tau[m] * tau[n]:
                mult_ok = False
print('[2] Hecke recursion ok: %s ; multiplicativity ok on %d coprime pairs: %s'
      % (hecke_ok, cnt, mult_ok))

# [3] SAME finite exact check, but the spec never says 'cuspidal':
# Eisenstein E_12 coefficients sigma_11(n) violate the identical bound.


def sigma11(n):
    return sum(d ** 11 for d in range(1, n + 1) if n % d == 0)


viol = [p for p in primes if p < 50 and sigma11(p) ** 2 > 4 * p ** 11]
print('[3] Eisenstein E12: sigma_11(2)=%d, 4*2^11 = %d -> bound violated at primes %s'
      % (sigma11(2), 4 * 2 ** 11, viol[:5]))
assert sigma11(2) ** 2 > 4 * 2 ** 11 and len(viol) > 0

# [4] A finite exact check cannot distinguish a true-bound sequence from a
# sequence that violates the bound just beyond the checked range.
P = 1000
b = {}
for p in primes:
    b[p] = tau[p] if p <= P else p ** 6  # p^6 > 2 p^5.5 for all p > 4
check_range = [p for p in primes if p <= P]
fake_passes = all(b[p] ** 2 <= 4 * p ** 11 for p in check_range)
fake_fails_later = [p for p in primes if p > P and b[p] ** 2 > 4 * p ** 11]
print('[4] fake sequence passes the finite exact check up to p<=%d: %s ; violates for %d later primes (first: %s)'
      % (P, fake_passes, len(fake_fails_later), fake_fails_later[:1]))
assert fake_passes and len(fake_fails_later) > 0

# [5] Statement is a fragment; for holomorphic forms the 'original' conjecture is Deligne's theorem (1974).
print('[5] Original weight-k holomorphic case is a theorem (Deligne 1974); statement text is a sentence fragment with no group, weight, or exponent.')

assert bound_ok and hecke_ok and mult_ok
print('RESULT: finite exact verification passes for Delta and fails/passes arbitrarily depending on unstated space and range; spec cannot certify any general claim.')

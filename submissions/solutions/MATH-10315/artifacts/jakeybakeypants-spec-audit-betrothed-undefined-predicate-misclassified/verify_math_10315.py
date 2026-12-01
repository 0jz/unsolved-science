import math

N = 120000

# Divisor-sum sieve (stdlib only)
sigma = [0] * (N + 1)
for d in range(1, N + 1):
    for k in range(d, N + 1, d):
        sigma[k] += d

def s(n):
    return sigma[n] - n

# Betrothed (quasi-amicable) pairs: s(m)=n+1 and s(n)=m+1, m<n
betrothed = []
for m in range(2, N + 1):
    n = s(m) - 1
    if m < n <= N and s(n) - 1 == m:
        betrothed.append((m, n))

# Degenerate m == n reading: s(n) = n+1 (quasi-perfect)
quasi_perfect = [n for n in range(2, N + 1) if s(n) == n + 1]

# Neighbouring (amicable) predicate: s(m)=n and s(n)=m, m<n
amicable = []
for m in range(2, N + 1):
    n = s(m)
    if m < n <= N and s(n) == m:
        amicable.append((m, n))

print('N =', N)
print('betrothed pairs found (m<n):', len(betrothed))
for p in betrothed:
    print('  ', p, 'parity', (p[0] % 2, p[1] % 2))
same_b = [p for p in betrothed if p[0] % 2 == p[1] % 2]
print('betrothed same-parity pairs:', same_b)
print('quasi-perfect (m=n degenerate betrothed) below N:', quasi_perfect)

same_a = [p for p in amicable if p[0] % 2 == p[1] % 2]
odd_odd = [p for p in same_a if p[0] % 2 == 1]
print('amicable pairs found:', len(amicable), ' same-parity:', len(same_a))
print('first same-parity amicable pairs:', same_a[:4])
print('odd-odd amicable pairs:', odd_odd[:3])

# Necessary condition for same parity: sigma(m)=sigma(n)=m+n+1 is odd,
# so each of m, n must be a square or twice a square.
def sq_or_2sq(x):
    r = math.isqrt(x)
    if r * r == x:
        return True
    if x % 2 == 0:
        r = math.isqrt(x // 2)
        return r * r == x // 2
    return False
print('known betrothed members that are square/2*square:',
      sum(1 for p in betrothed for x in p if sq_or_2sq(x)), 'of', 2 * len(betrothed))

# Assertions backing the audit claims
assert (48, 75) in betrothed and (140, 195) in betrothed
assert len(same_b) == 0            # nothing is found: finite search cannot settle the open question
assert (220, 284) in same_a        # same statement under 'amicable' reading is trivially YES
assert (12285, 14595) in odd_odd   # odd-odd witness under the wrong predicate
print('PROOF: the statement does not define the predicate. Under the neighbouring')
print('amicable definition the answer is trivially YES (e.g. 220,284 and 12285,14595),')
print('while under the true betrothed definition no same-parity witness exists to N.')
print('An exact_numeric_verifier can only certify a positive witness; a NO answer')
print('needs a formal proof, and no verifier predicate or witness schema is pinned.')

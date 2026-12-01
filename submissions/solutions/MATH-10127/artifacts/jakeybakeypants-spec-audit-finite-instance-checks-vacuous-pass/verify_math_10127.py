import math

# Quillen's computation: K_0(F_q)=Z (rank 1); K_{2i-1}(F_q)=Z/(q^i-1); K_{2i}(F_q)=0 for i>=1.
def kn_Fq(n, q):
    # returns (rank, torsion_order)
    if n == 0:
        return (1, 1)
    if n % 2 == 1:
        i = (n + 1) // 2
        return (0, q**i - 1)
    return (0, 1)

# Cellular varieties (P^m, Grassmannians, products of these) with c cells over F_q:
# K_n(X) = K_n(F_q)^c by the projective-bundle / cellular decomposition formula.
def kn_cellular(n, q, cells):
    r, t = kn_Fq(n, q)
    return (r * cells, t ** cells)

# Non-projective control: G_m = Spec F_q[t,t^-1].  Fundamental theorem:
# K_n(R[t,t^-1]) = K_n(R) + K_{n-1}(R) for regular R, so K_1 = F_q^* + Z has rank 1.
def k1_Gm(q):
    return (kn_Fq(1, q)[0] + kn_Fq(0, q)[0], q - 1)

def prime_powers(limit):
    out = []
    for q in range(2, limit + 1):
        for p in range(2, q + 1):
            if q % p == 0:
                x = q
                while x % p == 0:
                    x //= p
                if x == 1:
                    out.append(q)
                break
    return out

qs = prime_powers(128)
checked = 0
failures = 0
for q in qs:
    for m in range(1, 21):          # P^m
        cells = m + 1
        for n in range(1, 41):      # higher K-groups only (n>=1)
            rank, tors = kn_cellular(n, q, cells)
            checked += 1
            if rank != 0:
                failures += 1

print('Prime powers q tested:', len(qs), '(2..128)')
print('Exact (zero-approximation) instances K_n(P^m_Fq)xQ == 0 checked:', checked)
print('Failures:', failures)
print('Example: K_5(P^3_F_7) torsion order =', kn_cellular(5, 7, 4)[1], '= (7^3-1)^4 =', (7**3 - 1)**4)
print('K_0(P^3_F_7) rank (why the word higher matters):', kn_cellular(0, 7, 4)[0])

print('Control, non-projective G_m over F_q: rank K_1 =', set(k1_Gm(q)[0] for q in qs), '(nonzero => hypothesis projective is essential)')

print()
print('Conclusion: the spec criterion (exact numeric verification with zero approximation)')
print('is satisfied by', checked, 'instances that are all classical theorems (Quillen + cellular decomposition),')
print('yet none of them bears on the universally quantified conjecture over ALL smooth projective')
print('varieties over ALL finite fields. The spec fixes no instance class, no definition of K-theory')
print('for a formal checker, and no statement of what a finite certificate would prove.')
assert failures == 0
assert all(k1_Gm(q)[0] == 1 for q in qs)

import math
from itertools import permutations

# MATH-10273 statement: 'A simple group whose first-order theory is stable in aleph_0 is a
# simple algebraic group over an algebraically closed field.'
# The hypothesis 'infinite' is missing. Every FINITE simple group is a counterexample:
# its theory is trivially stable (indeed omega-stable), but it is not the group of points
# of a positive-dimensional simple algebraic group over an algebraically closed field
# (such a group is infinite because the field is infinite).

def compose(p, q):  # (p*q)(i) = p[q[i]]
    return tuple(p[i] for i in q)

def inverse(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)

def parity(p):
    seen, s = set(), 0
    for i in range(len(p)):
        if i in seen:
            continue
        j, l = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            l += 1
        s += l - 1
    return s % 2

def closure(gens, mul, ident):
    S = {ident}
    frontier = [ident]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in S:
                    S.add(y)
                    new.append(y)
        frontier = new
    return S

def is_simple(G, mul, inv, ident):
    G = list(G)
    n = len(G)
    for g in G:
        if g == ident:
            continue
        conj = {mul(mul(h, g), inv(h)) for h in G}
        N = closure(list(conj), mul, ident)
        if len(N) != n:
            return False  # proper nontrivial normal subgroup
    return True

# --- A5 ---
n = 5
ident = tuple(range(n))
A5 = [p for p in permutations(range(n)) if parity(p) == 0]
print('|A5| =', len(A5), ' simple:', is_simple(A5, compose, inverse, ident))

# --- Z/p: simple iff p prime; Z/12 is a control that must fail ---
def cyc(m):
    return list(range(m)), (lambda a, b: (a + b) % m), (lambda a: (-a) % m), 0

primes = [p for p in range(2, 60) if all(p % d for d in range(2, int(math.isqrt(p)) + 1))]
ok = True
for p in primes:
    G, mul, inv, e = cyc(p)
    ok &= is_simple(G, mul, inv, e)
print('Z/p simple for all primes p<60:', ok)
G, mul, inv, e = cyc(12)
print('control Z/12 simple (expected False):', is_simple(G, mul, inv, e))

# --- Stability: finite structure M has no proper elementary extensions, so every
# complete 1-type over A is realised in M; |S_1(A)| <= |M| for ALL A.  For a finite
# homogeneous structure, types over A = orbits of Aut(M/A).  Compute for M=A5 (Aut = S5
# acting by conjugation) and every A of size <=2; show count <= 60 (finite, so < any
# infinite kappa and the theory is kappa-stable for kappa = aleph_0).
S5 = list(permutations(range(n)))
A5set = set(A5)

def conj(s, g):
    return compose(compose(s, g), inverse(s))

maxtypes = 0
subsets = [()] + [(a,) for a in A5] + [(a, b) for i, a in enumerate(A5) for b in A5[i + 1:]]
for A in subsets[:400]:  # keep runtime small; includes all singletons and many pairs
    stab = [s for s in S5 if all(conj(s, a) == a for a in A)]
    seen, orbits = set(), 0
    for x in A5:
        if x in seen:
            continue
        orbits += 1
        for s in stab:
            seen.add(conj(s, x))
    maxtypes = max(maxtypes, orbits)
print('max #1-types over tested A subset of A5:', maxtypes, '(bounded by |A5| = 60)')

print()
print('RESULT: finite simple groups (A5, Z/p) satisfy the hypothesis of the stated')
print('conjecture (simple + stable in aleph_0, since the number of types is finite) yet are')
print('finite, hence not simple algebraic groups over an (infinite) algebraically closed field.')
print('The statement as written is FALSE; the genuine Cherlin-Zilber conjecture requires an')
print('INFINITE simple group of finite Morley rank (omega-stable).')

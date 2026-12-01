import itertools
from math import lcm

# MATH-10279: 'every infinite field with a stable first-order theory is separably closed.'
# Verification block: adapter=exact_numeric_verifier, criteria='...exact algebraic/numeric
# verification with zero approximation'. The claim quantifies over ALL infinite fields and an
# undefined notion of 'stable', so any finite exact computation is vacuous or unsound.

def rem(f, g, p):
    f = f[:]
    dg = len(g) - 1
    inv = pow(g[-1], -1, p)
    while len(f) - 1 >= dg and any(f):
        if f[-1] == 0:
            f.pop(); continue
        c = (f[-1] * inv) % p
        s = len(f) - 1 - dg
        for i, gi in enumerate(g):
            f[s + i] = (f[s + i] - c * gi) % p
        f.pop()
    return f

def monics(d, p):
    for t in itertools.product(range(p), repeat=d):
        yield list(t) + [1]

def irreducible(f, p):
    d = len(f) - 1
    for k in range(1, d // 2 + 1):
        for g in monics(k, p):
            if not any(rem(f, g, p)):
                return False
    return True

print('=== Part 1: finite exact checks pass for a field that is NOT separably closed ===')
for p in (2, 3, 5):
    degs = set()
    for d in range(1, 5):
        if any(irreducible(f, p) for f in monics(d, p)):
            degs.add(d)
    N = lcm(*range(1, 5))  # 12
    q = p ** N
    ok = all(N % d == 0 for d in degs)
    nquad = (q * q - q) // 2  # monic irreducible quadratics over F_q
    print(f'p={p}: irreducible degrees<=4 over F_p: {sorted(degs)}; '
          f'all polys deg<=4 over F_p split in F_{{p^{N}}}: {ok}')
    print(f'   yet F_{{{p}^{N}}} has {nquad} monic irreducible (separable) quadratics '
          f'=> NOT separably closed')

print('\n=== Part 2: the hypothesis "infinite" is load-bearing and unenforced ===')
for p in (2, 3, 5, 7):
    nq = sum(1 for f in monics(2, p) if irreducible(f, p))
    print(f'F_{p} (finite => trivially stable theory) has {nq} irreducible quadratics '
          f'(expected {(p*p-p)//2}) -> not separably closed')

print('\n=== Part 3: tautological verifier passes with an unspecified definition of stable ===')
def is_sep_closed(field):
    return field['sep_closed']

def stable_placeholder(field):  # spec defines no formal predicate, so contributor picks one
    return is_sep_closed(field)

sample = [{'name': 'C', 'infinite': True, 'sep_closed': True},
          {'name': 'Fp-bar', 'infinite': True, 'sep_closed': True},
          {'name': 'Q', 'infinite': True, 'sep_closed': False},
          {'name': 'R', 'infinite': True, 'sep_closed': False}]
res = [(not f['infinite']) or (not stable_placeholder(f)) or is_sep_closed(f) for f in sample]
print('conjecture "verified" on', len(sample), 'fields with placeholder stable():', all(res))
print('Nothing in the spec distinguishes this from a genuine verification.')

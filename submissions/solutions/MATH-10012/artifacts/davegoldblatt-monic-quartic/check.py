from itertools import product
from math import comb, isqrt


def trim(f, p):
    f = [x % p for x in f]
    while f and not f[-1]:
        f.pop()
    return f


def gcd_degree(f, g, p):
    f, g = trim(f, p), trim(g, p)
    while g:
        while len(f) >= len(g):
            scale = f[-1] * pow(g[-1], -1, p)
            start = len(f)-len(g)
            for i, coefficient in enumerate(g):
                f[start+i] -= scale * coefficient
            f = trim(f, p)
        f, g = g, f
    return len(f)-1


def hasse(f, order):
    return [comb(i, order)*f[i] for i in range(order, len(f))]


def value(f, x, p):
    return sum(a*x**i for i, a in enumerate(f)) % p


witnesses = {3: ([0, -1, 0, 0, 1], (1, 0, 0)),
             5: ([0, 0, -1, 0, 1], (0, 1, 0)),
             7: ([0, 2, -3, 0, 1], (1, -2, 0))}
for p, (f, roots) in witnesses.items():
    for i, x in enumerate(roots, 1):
        assert value(f, x, p) == value(hasse(f, i), x, p) == 0
    assert sum(value(f, x, p) == 0 for x in range(p)) >= 2

bad = []
for p in range(2, 98):
    if any(p % i == 0 for i in range(2, isqrt(p)+1)):
        continue
    polys = ([*cs, 1] for cs in product(range(2), repeat=4)) if p == 2 else (
        [0, b, a, 0, 1] for a, b in product(range(p), repeat=2))
    count = 0
    for f in polys:
        if any(f[1:4]) and all(gcd_degree(f, hasse(f, j), p) > 0 for j in (1, 2, 3)):
            count += 1
    if count:
        bad.append((p, count))
assert [p for p, count in bad] == [3, 5, 7]
print(f"Exceptional primes and counts of centered witnesses through 97: {bad}")

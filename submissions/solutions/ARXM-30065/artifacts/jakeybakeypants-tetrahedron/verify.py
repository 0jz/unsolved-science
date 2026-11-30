"""Exact finite certificates for the two bounds in Problem 7.4."""
from fractions import Fraction
from itertools import permutations, product, combinations


def compose(p, q):
    return tuple(p[i] for i in q)


def parity(p):
    return sum(p[i] > p[j] for i, j in combinations(range(4), 2)) % 2


def orbit(s, p):
    out = {p}
    q = compose(s, p)
    while q != p:
        out.add(q)
        q = compose(s, q)
    return out


def require(condition, description):
    if not condition:
        raise AssertionError(description)


identity = tuple(range(4))
group = tuple(permutations(identity))
klein = (
    identity, (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0),
)
require(all(compose(s, t) in klein for s, t in product(klein, repeat=2)),
        "Klein four closure")
require(all(compose(s, s) == identity for s in klein), "involutions")

# Sum monochromatic vertex counts over the three nonidentity involutions and
# both colors on a single regular Klein four orbit.
lower = min(
    Fraction(sum(
        c[slot] == c[klein.index(compose(s, t))]
        for slot, t in enumerate(klein) for s in klein[1:]
    ), 4 * 3 * 2)
    for c in product(range(2), repeat=4)
)
require(lower == Fraction(1, 6), "pointwise lower bound")

pairs = tuple(combinations(identity, 2))
counts = {
    (s, c): sum(
        all((parity(q) ^ (q[0] in pair)) == c for q in orbit(s, p))
        for pair in pairs for p in group
    )
    for s in group if s != identity for c in range(2)
}
require(len(counts) == 46, "all nonidentity symmetry and color pairs")
require(Fraction(max(counts.values()), len(group) * len(pairs)) == lower,
        "sharp upper bound")
print("[PASS] 16 Klein four colorings and 46 S4 symmetry/color orbit counts")

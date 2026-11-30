"""Exact piecewise-constant tests for recursive proportional division."""
from fractions import Fraction as F
from itertools import product


def value(dens, left, right):
    return sum(d * max(0, min(right, j + 1) - max(left, j))
               for j, d in enumerate(dens))


def mark(dens, left, right, target):
    # Earliest cut in this executable example. The proof permits any valid mark.
    start = left
    remaining = target
    for j, d in enumerate(dens):
        end = min(right, F(j + 1))
        if end <= start:
            continue
        if d > 0 and d * (end - start) >= remaining:
            return start + remaining / d
        remaining -= d * (end - start)
        start = end
    raise ValueError("unattained cut")


def divide(group, left, right):
    n = len(group)
    if n == 1:
        return [(group[0], left, right)], 0
    h = n // 2
    ranked = sorted((mark(d, left, right, F(h, n) * value(d, left, right)), i, d)
                    for i, d in enumerate(group))
    split = ranked[h - 1][0]
    a, qa = divide([d for _, _, d in ranked[:h]], left, split)
    b, qb = divide([d for _, _, d in ranked[h:]], split, right)
    return a + b, qa + qb + 2 * n


def verify(profile):
    n = len(profile)
    shares, queries = divide(profile, F(0), F(3))
    assert shares[0][1] == 0 and shares[-1][2] == 3
    assert all(a[2] == b[1] for a, b in zip(shares, shares[1:]))
    assert all(value(d, a, b) >= F(sum(d), n) for d, a, b in shares)
    assert queries <= 2 * n * (n - 1).bit_length()


if __name__ == '__main__':
    types = ((-2, 0, 4), (0, -1, 3), (1, 2, 0), (-1, 3, 2), (0, 0, 1))
    checked = 0
    for n in (2, 3, 4, 5):
        for group in product(types, repeat=n):
            verify(group)
            checked += 1
    # A second switch can destroy persistence even at a positive half mark.
    mixed = (6, -5, 5)
    first = mark(mixed, F(0), F(3), F(3))
    assert first == F(1, 2) and value(mixed, F(0), F(2)) == 1
    print(f"{checked} rational profiles passed; unrestricted prefix control 3 -> 1")

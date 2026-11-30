"""Exact check of the counterexample to Assumption (B)."""
from collections import Counter
from itertools import combinations, product
from math import comb


def homogeneous(variables, degree):
    if variables == 1:
        return [(degree,)]
    return [(i, *tail) for i in range(degree + 1)
            for tail in homogeneous(variables - 1, degree - i)]


def divisors(monomial):
    return set(product(*(range(exponent + 1) for exponent in monomial)))


def profile(maxima):
    closure = set().union(*(divisors(monomial) for monomial in maxima))
    counts = Counter(map(sum, closure))
    return tuple(counts[i] for i in range(max(counts) + 1))


def verify():
    h = profile([(4, 1)])
    h_prime = profile([(0, 0, 1, 3), (0, 2, 1, 1), (1, 1, 0, 2), (1, 3, 0, 0)])
    shifted = (1, *(a + b for a, b in zip(h[1:], h_prime)))
    assert shifted == (1, 3, 6, 9, 12, 5)
    assert all(a < b for a, b in zip(shifted, shifted[1:5]))
    assert shifted[5] < shifted[4]
    first_difference = (1, *(b - a for a, b in zip(shifted, shifted[1:5])))
    assert first_difference == profile([(4, 0), (3, 1), (2, 2)])

    quintics = homogeneous(3, 5)
    assert len(set(quintics)) == comb(7, 2) == 21
    quartic_shadows = []
    cubic_shadows = []
    for top in quintics:
        closure = divisors(top)
        quartic_shadows.append({lower for lower in closure if sum(lower) == 4})
        cubic_shadows.append({lower for lower in closure if sum(lower) == 3})
    totals = Counter()
    for indices in combinations(range(len(quintics)), 5):
        q = set().union(*(quartic_shadows[i] for i in indices))
        c = set().union(*(cubic_shadows[i] for i in indices))
        totals[len(c), len(q)] += 1
    assert sum(totals.values()) == comb(21, 5) == 20349
    assert totals[9, 12] == 0
    assert sum(n for (c, q), n in totals.items() if q == 12) == totals[10, 12] == 24
    print('Input profiles:', h, h_prime)
    print('Shifted sum:', shifted, 'first differences of prefix:', first_difference)
    print('All 20,349 possible 5-generator sets checked. None has (cubic, quartic) counts (9, 12).')


if __name__ == '__main__':
    verify()

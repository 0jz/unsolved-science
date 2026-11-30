#!/usr/bin/env python3
"""Independently verify two exact characteristic-two examples of the criterion."""

from collections import Counter
from math import prod

FIELD = range(8)


def multiply(x, y):
    """Multiply in F_2[alpha]/(alpha**3 + alpha + 1)."""
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 0b1011
    return result


def trace(x):
    squared = multiply(x, x)
    return x ^ squared ^ multiply(squared, squared)


def graph_directions(values, b):
    return [
        tuple(trace(multiply(b, values[x]) ^ multiply(a, x)) for x in FIELD)
        for a in FIELD
    ]


def section_count(left, right):
    return sum((x ^ y) == 0 for x in left for y in right)


def distance(left, right):
    return section_count(left, left) + section_count(right, right) - 2 * section_count(left, right)


def obstruction(left, right):
    return sum(prod(distance(g, h) for h in right) for g in left)


def check_map(values):
    directions = {b: graph_directions(values, b) for b in FIELD if b}
    multiplicities = {
        b: Counter(sum(1 - 2 * t for t in direction) for direction in row)
        for b, row in directions.items()
    }
    reference = directions[1]
    for b, row in directions.items():
        assert (obstruction(row, reference) == 0) == (multiplicities[b].keys() <= multiplicities[1].keys())
        assert (obstruction(reference, row) == 0) == (multiplicities[1].keys() <= multiplicities[b].keys())
    return multiplicities


def main():
    permutation = (2, 5, 6, 3, 0, 4, 1, 7)
    assert sorted(permutation) == list(FIELD)
    multiplicities = check_map(permutation)
    assert all(row.keys() == {-4, 0, 4} for row in multiplicities.values())
    b = next(b for b, row in multiplicities.items() if row != multiplicities[1])
    print(f"Permutation: all spectra are {{-4, 0, 4}}. Multiplicities at b=1 and b={b} differ.")
    for scalar in (1, b):
        print(f"  b={scalar}: {dict(sorted(multiplicities[scalar].items()))}")

    # The multiplicative group of F_8 has order 7.
    nonconstant_indicator = (0,) + (1,) * 7
    multiplicities = check_map(nonconstant_indicator)
    assert multiplicities[1].keys() == {-6, 2}
    assert multiplicities[2].keys() == {0, 8}
    print("x^7: spectra at b=1 and b=2 differ. Both obstruction tests agree.")


if __name__ == "__main__":
    main()

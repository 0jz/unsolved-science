#!/usr/bin/env python3
"""Exact regression checks for Question 7.7 on small odd-order groups."""

from itertools import product
from random import Random


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def reflections(table):
    """Build x -> g*x^-1*g for a multiplication table with identity 0."""
    n = len(table)
    inverse = [row.index(0) for row in table]
    result = [
        tuple(table[table[g][inverse[x]]][g] for x in range(n))
        for g in range(n)
    ]
    for g, reflection in enumerate(result):
        require(all(reflection[reflection[x]] == x for x in range(n)),
                "reflection must square to the identity")
        require([x for x, y in enumerate(reflection) if x == y] == [g],
                "the center must be the unique fixed point")
    for x in range(n):
        require(sorted(reflection[x] for reflection in result) == list(range(n)),
                "each ordered pair must have a unique center")
    return result


def verify_coloring(reflect, colors, r):
    n = len(colors)
    class_sizes = [colors.count(i) for i in range(r)]
    totals = [0] * r
    largest_slice = 0
    for g, reflection in enumerate(reflect):
        counts = [0] * r
        for x, y in enumerate(reflection):
            if colors[x] == colors[y]:
                counts[colors[x]] += 1
        for i, count in enumerate(counts):
            require(count % 2 == int(colors[g] == i), "incorrect slice parity")
            totals[i] += count
        largest_slice = max(largest_slice, *counts)
    require(totals == [size ** 2 for size in class_sizes], "incorrect pair totals")
    require(n < r ** 2 * largest_slice, "strict lower bound failed")
    return largest_slice


def cyclic(n):
    return [[(x + y) % n for y in range(n)] for x in range(n)]


def heisenberg_27():
    """Upper-unitriangular 3-by-3 matrices over F_3."""
    elements = tuple(product(range(3), repeat=3))
    index = {element: i for i, element in enumerate(elements)}

    def multiply(left, right):
        a, b, c = left
        d, e, f = right
        return ((a + d) % 3, (b + e) % 3, (c + f + a * e) % 3)

    return [[index[multiply(x, y)] for y in elements] for x in elements]


def main():
    total = 0
    for n in (1, 3, 5, 7, 9):
        reflect = reflections(cyclic(n))
        for r in (2, 3):
            for colors in product(range(r), repeat=n):
                verify_coloring(reflect, colors, r)
                total += 1
    print(f"PASS: {total} exhaustive cyclic colorings, including the integral threshold |G|/r² = 1")

    table = heisenberg_27()
    require(table[9][3] != table[3][9], "the order-27 group must be nonabelian")
    reflect = reflections(table)
    rng = Random(773)
    colors = [i for i in range(3) for _ in range(9)]
    for _ in range(100):
        rng.shuffle(colors)
        verify_coloring(reflect, colors, 3)
    print("PASS: 100 balanced three-colorings of the nonabelian Heisenberg group of order 27")
    print("PASS: unique centers, fixed-point parity, pair totals, and strict bounds")


if __name__ == "__main__":
    main()

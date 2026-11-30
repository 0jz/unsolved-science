#!/usr/bin/env python3
"""Exact, finite cross-checks of the Nambu micro-graph embedding in ARXM-30169."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import prod

# Graph numbers are from part VI Table 1, with encodings from part II Lemma 2.
SUNFLOWER = {
    10: ((0, 1, 4), (1, 6, 5), (4, 5, 6)),
    13: ((0, 2, 4), (1, 3, 5), (4, 2, 6)),
    20: ((0, 5, 4), (4, 3, 5), (1, 2, 6)),
    21: ((0, 5, 4), (1, 3, 5), (4, 2, 6)),
    24: ((0, 5, 4), (4, 6, 5), (1, 2, 6)),
    25: ((0, 5, 4), (1, 6, 5), (4, 2, 6)),
    29: ((0, 2, 4), (1, 3, 5), (4, 5, 6)),
    32: ((0, 2, 4), (4, 6, 5), (1, 5, 6)),
    33: ((0, 2, 4), (1, 6, 5), (4, 5, 6)),
    37: ((0, 5, 4), (1, 3, 5), (4, 5, 6)),
    38: ((0, 5, 4), (4, 3, 5), (4, 5, 6)),
    41: ((0, 5, 4), (4, 6, 5), (4, 5, 6)),
}
SUNFLOWER_LABELS = ("f", "rho", "rho", "rho", "a1", "a1", "a1")


def sign(perm):
    return (-1) ** sum(i > j for i, j in combinations(perm, 2))


@cache
def signed_permutations(dimension):
    return tuple((p, sign(p)) for p in permutations(range(dimension)))


def graph_terms(graph, labels, dimension):
    """Uncontracted coordinate formula. Every outgoing order is retained."""
    for assignment in product(signed_permutations(dimension), repeat=len(graph)):
        incoming = [[] for _ in labels]
        for targets, (indices, _) in zip(graph, assignment, strict=True):
            for target, index in zip(targets, indices, strict=True):
                incoming[target].append(index)
        factors = tuple(
            (label, tuple(sorted(indices)))
            for label, indices in zip(labels, incoming, strict=True)
        )
        yield prod(parity for _, parity in assignment), factors


def embed(graph, labels):
    """Append a separate degree-one leaf at each old Levi-Civita source."""
    return (
        tuple(targets + (len(labels) + i,) for i, targets in enumerate(graph)),
        labels + ("new",) * len(graph),
    )


def polynomial(graph, labels, dimension):
    coefficients = defaultdict(int)
    for parity, factors in graph_terms(graph, labels, dimension):
        coefficients[tuple(sorted(factors))] += parity
    return {monomial: value for monomial, value in coefficients.items() if value}


def evaluate(graph, labels, dimension, jet):
    return sum(
        parity * prod(jet(label, indices) for label, indices in factors)
        for parity, factors in graph_terms(graph, labels, dimension)
    )


def determinant(columns):
    return sum(
        parity * prod(columns[j][i] for j, i in enumerate(perm))
        for perm, parity in signed_permutations(len(columns))
    )


def restricted_jet(covector, jet):
    """Use an explicit pivot to construct a basis of the covector kernel."""
    dimension = len(covector)
    pivot = next((i for i, entry in enumerate(covector) if entry), None)
    if pivot is None:
        columns = ((0,) * dimension,) * (dimension - 1)
        scale = 0
    else:
        columns = tuple(
            tuple(
                -Fraction(covector[i], covector[pivot]) if j == pivot else int(i == j)
                for j in range(dimension)
            )
            for i in range(dimension) if i != pivot
        )
        transverse = tuple(
            Fraction(1, covector[pivot]) if j == pivot else 0 for j in range(dimension)
        )
        if any(sum(a * b for a, b in zip(covector, col, strict=True)) for col in columns):
            raise AssertionError("basis vector outside the kernel")
        scale = 1 / determinant(columns + (transverse,))

    @cache
    def pull(label, indices):
        value = sum(
            prod(columns[i][j] for i, j in zip(indices, coords, strict=True))
            * jet(label, tuple(sorted(coords)))
            for coords in product(range(dimension), repeat=len(indices))
        )
        return scale * value if label == "rho" else value

    return pull


def check_equal(actual, expected, case):
    if actual != expected:
        raise AssertionError(f"{case}: expected {expected}, got {actual}")


def main():
    for number, graph in SUNFLOWER.items():
        check_equal(polynomial(graph, SUNFLOWER_LABELS, 3), {}, f"3D graph {number}")
        check_equal(polynomial(*embed(graph, SUNFLOWER_LABELS), 4), {}, f"4D graph {number}")
    print("PASS: all 12 published vanishing sunflower graphs in 3D and their embeddings in 4D")

    # A single Nambu source and a two-source graph, each with two sinks.
    cases = (
        (((0, 1, 3),), ("f", "g", "rho", "a1")),
        (((0, 3, 4), (2, 1, 5)), ("f", "g", "rho", "rho", "a1", "a1")),
        (((0, 2, 4), (1, 3, 5), (1, 2, 6)), SUNFLOWER_LABELS),
        ((), ()),
    )
    covectors = ((0, 0, 0, 0), (0, 2, 3, 0), (2, -3, 5, 7), (0, 0, 0, -2))
    nonzero_counts = set()
    for covector in covectors:
        @cache
        def jet(label, indices):
            if label == "new":
                (index,) = indices
                return covector[index]
            seed = {"rho": 9, "a1": 4, "f": 7, "g": 17}[label]
            for index in indices:
                seed = seed * 17 + (index + 2) ** 3
            return Fraction(seed % 29 - 14, 1 + seed % 5)

        pull = restricted_jet(covector, jet)
        for graph, labels in cases:
            direct = evaluate(*embed(graph, labels), 4, jet)
            restricted = evaluate(graph, labels, 3, pull)
            check_equal(direct, restricted, (covector, graph))
            if direct:
                nonzero_counts.add(len(graph))

    check_equal(nonzero_counts, {0, 1, 2, 3}, "nonzero controls by source count")
    print("PASS: 16 exact rational restriction checks, with nonzero controls for 0–3 sources")
    print("ARXM-30169 verification passed")


if __name__ == "__main__":
    main()

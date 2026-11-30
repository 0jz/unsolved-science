#!/usr/bin/env python3
"""Verify the counterexample to purity in Question 31(2)."""

from collections import Counter
from itertools import combinations
from typing import TypeAlias

Permutation: TypeAlias = tuple[int, ...]

BOTTOM = (1,)
TOP = (2, 3, 5, 1, 6, 7, 4)
SHORT = ((1, 2), (1, 3, 2), (1, 3, 4, 2), (2, 3, 1, 5, 6, 4))
LONG = ((1, 2), (1, 3, 2), (1, 3, 4, 2), (3, 1, 4, 5, 2), (2, 4, 1, 5, 6, 3))
ZERO_SHORT = ((1, 2, 3), (1, 2, 4, 3), (2, 3, 1, 5, 4))
ZERO_LONG = ((1, 2, 3), (1, 2, 3, 4), (1, 2, 3, 4, 5), (1, 2, 4, 5, 6, 3))


def proper_patterns(word: Permutation) -> set[Permutation]:
    patterns = set()
    for size in range(1, len(word)):
        for subsequence in combinations(word, size):
            ranks = {value: rank for rank, value in enumerate(sorted(subsequence), 1)}
            patterns.add(tuple(ranks[value] for value in subsequence))
    return patterns


def verify_facets(
    label: str,
    vertices: set[Permutation],
    below: dict[Permutation, set[Permutation]],
    short: tuple[Permutation, ...],
    long: tuple[Permutation, ...],
) -> None:
    nodes = sorted(vertices, key=lambda v: (len(v), v))
    facets = set()
    for size in range(1, len(TOP) - 1):
        for candidate in combinations(nodes, size):
            if any(left not in below[right] for left, right in combinations(candidate, 2)):
                continue
            if any(
                all(v in below[u] or u in below[v] for u in candidate)
                for v in vertices.difference(candidate)
            ):
                continue
            facets.add(candidate)

    if short not in facets or long not in facets or len(short) == len(long):
        raise AssertionError(f"The proposed {label} chains do not certify nonpurity")

    print(f"{label} subcomplex: {len(vertices)} vertices")
    print(f"Facets by vertex count: {dict(sorted(Counter(map(len, facets)).items()))}")
    for chain in (short, long):
        labels = ["".join(map(str, word)) for word in chain]
        print(f"Maximal chain of dimension {len(chain) - 1}: {' < '.join(labels)}")


def main() -> None:
    if sorted(TOP) != list(range(1, len(TOP) + 1)):
        raise ValueError("The top word is not a permutation")

    interval = sorted(proper_patterns(TOP) | {TOP}, key=lambda word: (len(word), word))
    below = {word: proper_patterns(word) for word in interval}
    mu = {BOTTOM: 1}
    for word in interval[1:]:
        mu[word] = -sum(mu[lower] for lower in below[word])

    interior = set(interval) - {BOTTOM, TOP}
    nonzero = {word for word in interior if mu[word] != 0}
    print(f"Top permutation: {''.join(map(str, TOP))}, mu(1, top) = {mu[TOP]}")
    print(f"Closed interval: {len(interval)} permutations")
    verify_facets("Nonzero Möbius", nonzero, below, SHORT, LONG)
    verify_facets("Zero Möbius", interior - nonzero, below, ZERO_SHORT, ZERO_LONG)
    print("PASS: both induced subcomplexes have facets of unequal dimensions")


if __name__ == "__main__":
    main()

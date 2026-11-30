"""Exact local and polynomial certificates for the two-column reduction."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, prod


def require(condition, description):
    if not condition:
        raise ValueError(description)


def boundary_signature():
    half = Fraction(1, 2)
    weights = ((-1, half, 1), (-1, half, 1), (1, -half, -half))
    labels = set(range(3))
    ports = (0, 1)
    signature = {}
    for size in range(3):
        for entries in combinations(ports, size):
            for exits in combinations(ports, size):
                rows = sorted(labels.difference(exits))
                scores = defaultdict(Fraction)
                for columns in permutations(sorted(labels.difference(entries))):
                    edges = dict(zip(rows, columns, strict=True))
                    remaining = labels.copy()
                    routing = []
                    for entry in entries:
                        vertex = entry
                        remaining.remove(vertex)
                        while vertex in edges:
                            vertex = edges[vertex]
                            remaining.remove(vertex)
                        routing.append(vertex)
                    cycles = 0
                    while remaining:
                        vertex = min(remaining)
                        while vertex in remaining:
                            remaining.remove(vertex)
                            vertex = edges[vertex]
                        cycles += 1
                    scores[tuple(routing)] += (-2) ** cycles * prod(
                        weights[row][col] for row, col in edges.items()
                    )
                signature[entries, exits] = dict(scores)
    expected = {
        (entries, exits): {exits: int(entries == exits and len(entries) != 1)}
        for entries, exits in signature
    }
    require(len(signature) == 6 and signature == expected, "boundary routing")
    print("[PASS] All six balanced port configurations, grouped by routing")


def padding_curvature():
    # Keys (a, b) represent j**a * L**b. This is twice
    # C(j+2, 2) - 3*C(j-L+1, 2), expanded over Z[j,L].
    twice_cube_coefficient = {
        (2, 0): -2, (1, 1): 6, (0, 2): -3, (0, 1): 3, (0, 0): 2,
    }

    def translate(poly, shift):
        shifted = defaultdict(int)
        for (j_degree, length_degree), coefficient in poly.items():
            for degree in range(j_degree + 1):
                shifted[degree, length_degree] += (
                    coefficient * comb(j_degree, degree) * shift ** (j_degree - degree)
                )
        return shifted

    # Average the two neighboring cube coefficients for the even case.
    prior = translate(twice_cube_coefficient, -1)
    four_times_padding_coefficient = {
        power: twice_cube_coefficient.get(power, 0) + prior[power]
        for power in twice_cube_coefficient.keys() | prior.keys()
    }
    above = translate(four_times_padding_coefficient, 1)
    below = translate(four_times_padding_coefficient, -1)
    curvature = {}
    for power in four_times_padding_coefficient.keys() | above.keys() | below.keys():
        value = Fraction(
            above[power] - 2 * four_times_padding_coefficient.get(power, 0) + below[power],
            4,
        )
        if value:
            curvature[power] = value
    require(curvature == {(0, 0): -2}, "padding second difference in Q[j,L]")
    print("[PASS] Symbolic second difference on the entire quadratic window")


if __name__ == "__main__":
    boundary_signature()
    padding_curvature()

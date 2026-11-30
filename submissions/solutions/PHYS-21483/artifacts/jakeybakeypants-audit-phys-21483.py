#!/usr/bin/env python3
"""Verify a convergent seven-agent orbit whose proximity digraph never freezes.

The limiting vector and affine orbit are from Hegarty, Ognissanti, and
Wedin, arXiv:2610.03229, Section 2. The radii below are selected to give
the same construction with a direct rational interval certificate.
"""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen


DOI = "10.1137/11082751x"
LIMIT = (0, 36, 72, 84, 96, 132, 168)
OFFSET = (0, 2, -3, 0, 3, -2, 0)
RADII = (18, 43, 46, 12, 46, 43, 18)
DECAY = -Fraction(1, 6)


def check_reference():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "UnsolvedScience-PHYS-21483/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        record = json.load(response)["message"]
    title = record["title"][0]
    if record["DOI"].casefold() != DOI or not title.casefold().startswith(
        "opinion dynamics in heterogeneous networks"
    ):
        raise ValueError(f"Unexpected Crossref record for {DOI}: {title}")
    print(f"Crossref {DOI}: {title}")


def opinions(amplitude):
    return tuple(base + amplitude * offset for base, offset in zip(LIMIT, OFFSET))


def confidence_graph(values):
    return tuple(
        tuple(j for j, other in enumerate(values) if abs(value - other) <= radius)
        for value, radius in zip(values, RADII)
    )


def confirm_interval_graph(sign):
    """Certify one graph for every nonzero amplitude between 0 and sign."""
    outer = opinions(sign)
    assert tuple(sorted(outer)) == outer
    assert tuple(sorted(LIMIT)) == LIMIT
    # The entries stay ordered by linear interpolation, so their pairwise
    # distances are affine on this interval. The endpoint at zero is open.
    graph = confidence_graph(outer)
    for i, (radius, neighbors) in enumerate(zip(RADII, graph)):
        for j in range(len(outer)):
            inner_gap = abs(LIMIT[i] - LIMIT[j]) - radius
            outer_gap = abs(outer[i] - outer[j]) - radius
            if j in neighbors:
                assert max(inner_gap, outer_gap) <= 0
            else:
                assert inner_gap >= 0 and outer_gap > 0
    return graph


def check_certificate():
    even_graph = confirm_interval_graph(1)
    odd_graph = confirm_interval_graph(-1)
    # Averaging the constant and linear coefficients separately proves the
    # transition for the entire positive and negative amplitude intervals.
    for graph in (even_graph, odd_graph):
        for i, neighbors in enumerate(graph):
            mean_limit = Fraction(sum(LIMIT[j] for j in neighbors), len(neighbors))
            mean_offset = Fraction(sum(OFFSET[j] for j in neighbors), len(neighbors))
            assert mean_limit == LIMIT[i]
            assert mean_offset == DECAY * OFFSET[i]
    assert even_graph[3] == (3,)
    assert odd_graph[3] == (2, 3, 4)
    assert -1 < DECAY < 0
    print("Exact orbit converges and agent 4 alternates neighborhoods forever.")


def check_rounding_control():
    # Each opinion is within half a grid tick of its integer limit from t=9.
    # The error magnitude decreases with t, and equality never occurs.
    half_tick = Fraction(1, 2 * 10**6)
    assert max(map(abs, OFFSET)) * abs(DECAY)**9 < half_tick
    rounded_graph = confidence_graph(LIMIT)
    for time in (9, 10):
        exact = opinions(DECAY**time)
        rounded = tuple(round(value, 6) for value in exact)
        assert rounded == LIMIT
        assert confidence_graph(rounded) == rounded_graph
        assert confidence_graph(exact)[3] == ((2, 3, 4) if time % 2 else (3,))
    print("Rounding to six decimals makes the graph appear constant from t=9.")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_reference()
    check_certificate()
    check_rounding_control()


if __name__ == "__main__":
    main()

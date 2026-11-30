#!/usr/bin/env python3
"""Exhaustively verify the square-join witness for Problem 15."""

from collections import Counter
from itertools import product


def require(condition, message):
    if not condition:
        raise SystemExit(f"FAIL {message}")


def square_faces(offset):
    vertices = [frozenset({offset + i}) for i in range(4)]
    edges = [vertices[i] | vertices[(i + 1) % 4] for i in range(4)]
    return [frozenset(), *vertices, *edges, frozenset(range(offset, offset + 4))]


def main():
    first = square_faces(0)
    second = square_faces(4)
    square_ranks = (0, 1, 1, 1, 1, 2, 2, 2, 2, 3)
    ranks = {
        a | b: square_ranks[i] + square_ranks[j]
        for (i, a), (j, b) in product(enumerate(first), enumerate(second))
    }

    bottom = frozenset()
    top = frozenset(range(8))
    require(len(ranks) == 100 and ranks[bottom] == 0 and ranks[top] == 6,
            "ambient bounded rank-5 poset")
    require(all(bottom <= face <= top for face in ranks), "bounds")

    section_count = 0
    for lower, upper in product(ranks, repeat=2):
        if not lower < upper:
            continue
        section_count += 1
        gap = ranks[upper] - ranks[lower]
        require(gap > 0, f"strict rank increase in {lower}, {upper}")
        interval = {face for face in ranks if lower < face < upper}
        require(any(ranks[face] == ranks[lower] + 1 for face in interval | {upper}),
                f"rank step in {lower}, {upper}")
        if gap == 2:
            require(len(interval) == 2, f"diamond in {lower}, {upper}")
        elif gap >= 3:
            pending = [next(iter(interval))]
            seen = set(pending)
            while pending:
                current = pending.pop()
                neighbors = {
                    face for face in interval - seen if face <= current or current <= face
                }
                pending.extend(neighbors)
                seen.update(neighbors)
            require(seen == interval, f"strong connectivity in {lower}, {upper}")

    facets = {face for face, rank in ranks.items() if rank == 5}
    vertices = {face for face, rank in ranks.items() if rank == 1}
    facet = first[-1] | second[5]
    vertex = frozenset({0})
    other_vertex = frozenset({4})
    facet_orbit, vertex_orbit = set(), set()
    for rotation_a, rotation_b, exchange in product(range(4), range(4), (False, True)):
        rotation = (rotation_a, rotation_b)
        permutation = [
            4 * (i // 4 ^ exchange) + (i % 4 + rotation[i // 4]) % 4 for i in range(8)
        ]

        def image(face):
            return frozenset(permutation[i] for i in face)

        # A vertex permutation preserves inclusion in both directions.
        require(len(set(permutation)) == 8, "vertex permutation")
        require(all(ranks.get(image(face)) == rank for face, rank in ranks.items()),
                "rank-preserving face permutation")
        facet_orbit.add(image(facet))
        vertex_orbit.add(image(vertex))

    require(facet_orbit == facets, "facets form one orbit")
    require(vertex_orbit == vertices, "vertices form one orbit")
    require(vertex < facet and other_vertex < facet, "both vertices belong to the facet")

    def figure_counts(v):
        return Counter(rank - ranks[v] for face, rank in ranks.items() if v <= face <= facet)

    left, right = figure_counts(vertex), figure_counts(other_vertex)
    require((left.total(), right.total()) == (16, 20), "vertex-figure cardinalities")
    require((left[1], right[1]) == (4, 5), "vertex-figure vertex counts")

    print(f"PASS rank-5 polytope with {len(ranks)} faces and {section_count} proper intervals checked")
    print(f"PASS one orbit of {len(facets)} facets and one orbit of {len(vertices)} vertices")
    print("PASS one facet has vertex figures with 16 and 20 faces (4 and 5 vertices)")
    print("PASS Cunningham–Pellicer Problem 15: the amalgamation exists")


if __name__ == "__main__":
    main()

"""Exact growing non-isomorphic control pairs for classical 2-WL."""

from collections import Counter
from itertools import combinations, product
import json
import random

COPIES = (1, 2, 4, 8)
CYCLE_LENGTHS = (5, 8, 12)
SHIFTS = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}


def base_graphs():
    vertices = list(product(range(4), repeat=2))
    rook = [
        {j for j, (c, d) in enumerate(vertices) if i != j and (a == c or b == d)}
        for i, (a, b) in enumerate(vertices)
    ]
    shrikhande = [
        {j for j, (c, d) in enumerate(vertices) if ((a - c) % 4, (b - d) % 4) in SHIFTS}
        for a, b in vertices
    ]
    return rook, shrikhande


def blow_up(adjacency, copies):
    return [
        {neighbor * copies + j for neighbor in adjacency[i // copies] for j in range(copies)}
        for i in range(len(adjacency) * copies)
    ]


def cartesian_cycle(adjacency, length):
    return [
        {neighbor * length + i for neighbor in neighbors}
        | {vertex * length + (i - 1) % length, vertex * length + (i + 1) % length}
        for vertex, neighbors in enumerate(adjacency)
        for i in range(length)
    ]


def relabel(adjacency, seed):
    order = list(range(len(adjacency)))
    random.Random(seed).shuffle(order)
    inverse = {old: new for new, old in enumerate(order)}
    return [{inverse[j] for j in adjacency[i]} for i in order], order


def four_cliques(adjacency):
    count = 0
    for a, neighbors in enumerate(adjacency):
        for b in neighbors:
            if a >= b:
                continue
            common = neighbors & adjacency[b]
            for c in common:
                if b < c:
                    count += sum(c < d for d in common & adjacency[c])
    return count


def initial_colours(adjacency):
    return [[0 if a == b else 1 if b in neighbors else 2 for b in range(len(adjacency))]
            for a, neighbors in enumerate(adjacency)]


def histogram(colours):
    return Counter(colour for row in colours for colour in row)


def refine(colours, palette):
    columns = list(zip(*colours))
    return [[
        palette.setdefault(
            (row[j], tuple(sorted(Counter(zip(row, column)).items()))), len(palette)
        )
        for j, column in enumerate(columns)
    ] for row in colours]


def refinement_comparison(left, right):
    a, b = initial_colours(left), initial_colours(right)
    rounds = 0
    while True:
        ha, hb = histogram(a), histogram(b)
        if ha != hb:
            return False, rounds, sorted(ha.values())
        palette = {}
        a, b = refine(a, palette), refine(b, palette)
        rounds += 1
        if len(palette) == len(ha):
            return True, rounds, sorted(ha.values())


def relabelling_control(left, seed):
    shuffled, order = relabel(left, seed)
    proof = all({order[j] for j in shuffled[i]} == left[order[i]]
                for i in range(len(left)))
    return proof and refinement_comparison(left, shuffled)[0]


def connected(adjacency):
    visited = {0}
    frontier = [0]
    while frontier:
        next_vertices = adjacency[frontier.pop()] - visited
        visited.update(next_vertices)
        frontier.extend(next_vertices)
    return len(visited) == len(adjacency)


def check_pair(left, right, degree, expected_cliques, seed):
    right, _ = relabel(right, seed)
    for graph in (left, right):
        assert connected(graph)
        assert {len(neighbors) for neighbors in graph} == {degree}
        assert all(i not in neighbors and all(i in graph[j] for j in neighbors)
                   for i, neighbors in enumerate(graph))
    clique_counts = [four_cliques(left), four_cliques(right)]
    assert clique_counts == expected_cliques
    equal, rounds, colour_counts = refinement_comparison(left, right)
    positive = relabelling_control(left, seed + 871)
    assert equal and positive
    assert not refinement_comparison(left, [set() for _ in left])[0]
    return {
        "vertices_per_graph": len(left),
        "degree": degree,
        "both_connected": True,
        "distinct_open_neighbourhood_counts": [
            len({frozenset(neighbors) for neighbors in graph}) for graph in (left, right)
        ],
        "equal_stable_color_histograms": equal,
        "rounds_including_stability_check": rounds,
        "stable_color_class_sizes": colour_counts,
        "exact_four_clique_counts": clique_counts,
        "relabeled_isomorphic_control_agrees": positive,
        "different_degree_nonisomorphic_control_detected": True,
    }


def main():
    rook, shrikhande = base_graphs()
    for graph in (rook, shrikhande):
        assert {len(neighbors) for neighbors in graph} == {6}
        assert {len(a & b) for a, b in combinations(graph, 2)} == {2}
    blowups, cycles = [], []
    for copies in COPIES:
        left, right = blow_up(rook, copies), blow_up(shrikhande, copies)
        blowups.append({
            "clones_per_vertex": copies,
            **check_pair(left, right, 6 * copies, [8 * copies**4, 0], seed=57 + copies),
        })
    for length in CYCLE_LENGTHS:
        left, right = cartesian_cycle(rook, length), cartesian_cycle(shrikhande, length)
        comparison = check_pair(left, right, 8, [8 * length, 0], seed=205 + length)
        assert comparison["distinct_open_neighbourhood_counts"] == [len(left), len(right)]
        cycles.append({
            "cycle_length": length,
            **comparison,
        })
    print(json.dumps({
        "ordered_base_graph_pair": ["4x4 rook", "Shrikhande"],
        "independent_set_blowups": blowups,
        "cartesian_cycle_products": cycles,
    }, indent=2))


if __name__ == "__main__":
    main()

"""Check the cycle counts and graph certificates for ARXM-30137, Problem 2.1."""

import csv
from collections import Counter, defaultdict
from itertools import combinations
from math import factorial
from pathlib import Path


def edge(u, v):
    return tuple(sorted((u, v)))


def cycle_edges(vertices):
    return {edge(u, v) for u, v in zip(vertices, vertices[1:] + vertices[:1])}


def simple_cycle_count(n):
    """Inclusion-exclusion over overlaps with the fixed Hamilton cycle."""
    answer = (-1) ** n  # The second cycle contains every edge of the first.
    for mask in range((1 << n) - 1):
        selected = mask.bit_count()
        paths = sum(
            bool(mask & (1 << i)) and not mask & (1 << ((i - 1) % n))
            for i in range(n)
        )
        containing = (2**paths * factorial(n - selected - 1)) // 2
        answer += (-1) ** selected * containing
    return answer


def check_histogram(path):
    totals = defaultdict(Counter)
    zero = defaultdict(Counter)
    cancellation = defaultdict(Counter)
    seen = set()
    with path.open(newline='') as source:
        for row in csv.DictReader(source):
            n, simple, magnitude, colorable, count = map(int, row.values())
            key = (n, simple, magnitude, colorable)
            assert key not in seen
            seen.add(key)
            assert simple in (0, 1) and colorable in (0, 1)
            assert count > 0 and magnitude >= 0 and magnitude % 6 == 0
            assert magnitude == 0 or colorable
            totals[n][simple] += count
            if magnitude == 0:
                zero[n][simple] += count
                if colorable:
                    cancellation[n][simple] += count
    assert set(totals) == set(range(3, 13))
    print('n  pairs      zero      cancel    simple    simple-zero  simple-cancel')
    for n in sorted(totals):
        assert totals[n].total() == factorial(n - 1) // 2
        assert totals[n][1] == simple_cycle_count(n)
        print(f'{n:2} {totals[n].total():9} {zero[n].total():9} '
              f'{cancellation[n].total():9} {totals[n][1]:9} '
              f'{zero[n][1]:12} {cancellation[n][1]:14}')


def witness(m):
    """Line graph of the cubic splice of K3,3 and the m-prism."""
    k33 = {(u, v) for u in range(3) for v in range(3, 6)}
    prism_top = list(range(6, 6 + m))
    prism_bottom = list(range(6 + m, 6 + 2 * m))
    prism = cycle_edges(prism_top) | cycle_edges(prism_bottom)
    prism.update(zip(prism_top, prism_bottom))
    prism_path = prism_top[1:] + prism_bottom[::-1]
    k33_path = [3, 1, 4, 2, 5]
    glued = {
        edge(k33_path[-1], prism_path[0]),
        edge(prism_path[-1], k33_path[0]),
        edge(4, prism_top[-1]),
    }
    cubic = {e for e in k33 | prism if 0 not in e and 6 not in e} | glued
    ordered_cubic = sorted(cubic)
    index = {e: i for i, e in enumerate(ordered_cubic)}
    base_cycle = k33_path + prism_path
    base_hamilton_edges = cycle_edges(base_cycle)
    assert base_hamilton_edges <= cubic
    assert Counter(v for e in cubic for v in e) == Counter({v: 3 for v in base_cycle})
    matching = cubic - base_hamilton_edges
    assert Counter(v for e in matching for v in e) == Counter({v: 1 for v in base_cycle})
    matching_at = {v: e for e in matching for v in e}
    hamilton_edge_order = [edge(u, v) for u, v in zip(base_cycle, base_cycle[1:] + base_cycle[:1])]
    colors = {index[e]: i % 2 for i, e in enumerate(hamilton_edge_order)}
    colors.update({index[e]: 2 for e in matching})
    cycles = ([], [])
    for e, v in zip(hamilton_edge_order, base_cycle[1:] + base_cycle[:1]):
        for path in cycles:
            path.append(index[e])
        matching_edge = matching_at[v]
        cycles[matching_edge.index(v)].append(index[matching_edge])
    graph = {edge(i, j) for (i, e), (j, f) in combinations(enumerate(ordered_cubic), 2)
             if set(e) & set(f)}
    swap = {1: 2, 2: 1}
    involution = [index[edge(swap.get(u, u), swap.get(v, v))] for u, v in ordered_cubic]
    return graph, cycles, colors, involution


def check_witnesses():
    for m in range(3, 31):
        graph, cycles, colors, involution = witness(m)
        size = 3 * m + 6
        for cycle in cycles:
            assert sorted(cycle) == list(range(size))
        first, second = map(cycle_edges, cycles)
        assert not first & second and first | second == graph
        assert Counter(v for e in graph for v in e) == Counter({v: 4 for v in range(size)})
        assert all(colors[u] != colors[v] for u, v in graph)
        assert all(involution[involution[v]] == v for v in range(size))
        assert {edge(involution[u], involution[v]) for u, v in graph} == graph
        assert sum(involution[u] == v for u, v in graph) == 3
        neighbors = defaultdict(set)
        for u, v in graph:
            neighbors[u].add(v)
            neighbors[v].add(u)
        assert all(neighbors[u] - {v} != neighbors[v] - {u} for u, v in graph)
    print('Verified Hamilton decompositions, 3-colorings, involutions, and absence of '
          'adjacent twins for m=3,...,30.')


if __name__ == '__main__':
    check_histogram(Path(__file__).with_name('alon_tarsi_histogram.csv'))
    check_witnesses()

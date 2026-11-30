#!/usr/bin/env python3
"""Construct integer two-fissions and verify their halving-line counts."""

import argparse
from collections import Counter, deque
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from math import comb, lcm
from pathlib import Path


def read_points(path):
    rows = [line.split() for line in path.read_text().splitlines() if line.strip()]
    if len(rows[0]) == 1:
        assert int(rows.pop(0)[0]) == len(rows)
    assert all(len(row) == 2 for row in rows)
    points = [tuple(map(Fraction, row)) for row in rows]
    denominator = lcm(*(value.denominator for point in points for value in point))
    return [(int(x * denominator), int(y * denominator)) for x, y in points]


def subtract(a, b):
    return a[0] - b[0], a[1] - b[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def analyze(points):
    n = len(points)
    assert n >= 2 and n % 2 == 0 and len(set(points)) == n
    left = [[0] * n for _ in points]
    for i in range(n - 2):
        ax, ay = points[i]
        for j in range(i + 1, n - 1):
            dx, dy = points[j][0] - ax, points[j][1] - ay
            for k in range(j + 1, n):
                x, y = points[k]
                sign = dx * (y - ay) - dy * (x - ax)
                assert sign != 0, f'collinear points {i + 1}, {j + 1}, {k + 1}'
                positive = sign > 0
                left[i][j] += positive
                left[i][k] += not positive
                left[j][k] += positive

    graph = [set() for _ in points]
    edges = set()
    separating = 0
    for i, j in combinations(range(n), 2):
        c = left[i][j]
        separating += c * (n - 2 - c)
        if c == (n - 2) // 2:
            graph[i].add(j)
            graph[j].add(i)
            edges.add((i, j))
    # A convex four-set has two separating pairs and a nonconvex one has three.
    crossings = 3 * comb(n, 4) - separating
    return graph, edges, crossings


def explore(graph, roots):
    parents = dict.fromkeys(roots)
    queue = deque(roots)
    while queue:
        node = queue.popleft()
        for neighbor in sorted(graph[node]):
            if neighbor not in parents:
                parents[neighbor] = node
                queue.append(neighbor)
    return parents


def ancestors(node, parents):
    chain = []
    while node is not None:
        chain.append(node)
        node = parents[node]
    return chain


def directed_choices(graph):
    aims = {}
    components = []
    for first in range(len(graph)):
        if first in aims:
            continue
        parents = explore(graph, [first])
        size = len(parents)
        edge_count = sum(len(graph[v]) for v in parents) // 2
        components.append({'vertices': size, 'edges': edge_count})
        if edge_count == size - 1:
            aims.update(parents)
            continue

        choices = ((a, b) for a in sorted(parents) for b in sorted(graph[a])
                   if a < b and parents[a] != b and parents[b] != a)
        a, b = next(choices)
        a_path = ancestors(a, parents)
        b_path = ancestors(b, parents)
        common = next(v for v in a_path if v in b_path)
        cycle = a_path[:a_path.index(common) + 1] + list(reversed(b_path[:b_path.index(common)]))
        assert len(cycle) >= 3
        aims.update(explore(graph, cycle))
        aims.update(zip(cycle, cycle[1:] + cycle[:1], strict=True))

    assert all(j is None or (j in graph[i] and aims[j] != i) for i, j in aims.items())
    return aims, components


def double_points(points, aims):
    directions = []
    for i, point in enumerate(points):
        target = aims[i]
        if target is not None:
            directions.append(subtract(points[target], point))
        else:
            forbidden = [subtract(other, point) for other in points if other != point]
            slope = next(k for k in range(len(points)) if all(det((1, k), d) for d in forbidden))
            directions.append((1, slope))

    rx = max(x for x, _ in points) - min(x for x, _ in points)
    ry = max(y for _, y in points) - min(y for _, y in points)
    coordinate_range = max(rx, ry)
    max_offset = max(max(abs(x), abs(y)) for x, y in directions)
    scale = 1 + 8 * coordinate_range * max_offset + 8 * max_offset ** 2
    doubled = [(scale * x + s * dx, scale * y + s * dy)
               for (x, y), (dx, dy) in zip(points, directions, strict=True) for s in (-1, 1)]
    return doubled, scale


def verify_doubling(aims, before, after):
    inside = {i // 2 for i, j in after if i // 2 == j // 2}
    between = Counter((i // 2, j // 2) for i, j in after if i // 2 != j // 2)
    assert inside == {i for i, j in aims.items() if j is not None}
    assert between == Counter({edge: 2 for edge in before})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output_directory', type=Path, nargs='?')
    parser.add_argument('--rounds', type=int, default=1)
    parser.add_argument('--verify', action='store_true', help='count a supplied point file without generating a lift')
    args = parser.parse_args()
    source = args.source
    points = read_points(source)
    graph, edges, crossings = analyze(points)
    if args.verify:
        _, components = directed_choices(graph)
        print(json.dumps({'n': len(points), 'halving_lines': len(edges), 'crossings': crossings,
                          'components': components, 'sha256': hashlib.sha256(source.read_bytes()).hexdigest()}))
        return
    if args.output_directory is None or args.rounds < 1:
        parser.error('supply an output directory and a positive number of rounds to generate a lift')
    args.output_directory.mkdir(parents=True, exist_ok=True)
    for _ in range(args.rounds):
        aims, components = directed_choices(graph)
        doubled, scale = double_points(points, aims)
        next_graph, next_edges, next_crossings = analyze(doubled)
        verify_doubling(aims, edges, next_edges)
        _, next_components = directed_choices(next_graph)
        output = args.output_directory / f'n{len(doubled)}_H{len(next_edges)}.txt'
        output.write_text(''.join(f'{x} {y}\n' for x, y in doubled))
        print(json.dumps({
            'source': str(source), 'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
            'seed_n': len(points), 'seed_halving_lines': len(edges), 'seed_crossings': crossings,
            'seed_components': components, 'scale': str(scale),
            'active_clusters': sum(j is not None for j in aims.values()),
            'n': len(doubled), 'halving_lines': len(next_edges), 'crossings': next_crossings,
            'components': next_components,
            'output': str(output), 'output_sha256': hashlib.sha256(output.read_bytes()).hexdigest(),
        }), flush=True)
        source = output
        points, graph, edges, crossings = doubled, next_graph, next_edges, next_crossings


if __name__ == '__main__':
    main()

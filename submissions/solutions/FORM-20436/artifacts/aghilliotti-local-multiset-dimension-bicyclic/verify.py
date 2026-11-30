"""Exact local multiset dimension on intersecting-cycle bicyclic graphs."""
from collections import deque
from itertools import combinations, combinations_with_replacement, pairwise
from random import Random


def theta_paths(lengths):
    paths = []
    vertex = 2
    for length in lengths:
        internal = list(range(vertex, vertex + length - 1))
        paths.append([0, *internal, 1])
        vertex += length - 1
    return paths


def decode_theta(paths):
    positions = {vertex: (path_id, position)
                 for path_id, path in enumerate(paths)
                 for position, vertex in enumerate(path[1:-1], 1)}
    shortest = min(len(path) - 1 for path in paths)
    endpoint_distance = {0: (0, shortest), 1: (shortest, 0)}
    for vertex, (path_id, position) in positions.items():
        length = len(paths[path_id]) - 1
        endpoint_distance[vertex] = (
            min(position, shortest + length - position),
            min(length - position, shortest + position),
        )
    return positions, endpoint_distance


def distance_on_path(projected, path_id, length, index, positions, endpoints):
    left, right = endpoints[projected]
    distance = min(left + index, right + length - index)
    if projected in positions:
        other_path, position = positions[projected]
        if other_path == path_id:
            distance = min(distance, abs(index - position))
    return distance


def add_breakpoints(path_id, length, projected, positions, endpoints, indices):
    left, right = endpoints[projected]
    lines = [(1, left), (-1, right + length)]
    if projected in positions and positions[projected][0] == path_id:
        _, position = positions[projected]
        indices.add(position)
        lines.extend([(1, -position), (-1, position)])
    for (slope_a, bias_a), (slope_b, bias_b) in combinations(lines, 2):
        if slope_a == slope_b:
            continue
        twice_root = (bias_b - bias_a) * slope_a
        lower = twice_root // 2
        upper = (twice_root + 1) // 2
        indices.update(index for index in (lower, upper) if 0 <= index <= length)


def free_difference(lower, upper, forbidden):
    # A forbidden triple (a,b,p) denotes all integers in [a,b] of parity p.
    for parity in (0, 1):
        candidate = lower + (parity - lower) % 2
        for start, end in sorted((a, b) for a, b, p in forbidden if p == parity):
            if candidate < start:
                break
            if candidate <= end:
                candidate = end + 2
        if candidate <= upper:
            return candidate
    return None


def pair_difference(paths, heights, p, q, positions, endpoints):
    lower, upper = -heights[q], heights[p]
    other_path, position = positions.get(q, (0, 0 if q == 0 else len(paths[0])-1))
    distance = distance_on_path(p, other_path, len(paths[other_path])-1, position,
                                positions, endpoints)
    forbidden = []
    first_bridge = distance + 1
    for start, end in ((lower, -first_bridge), (first_bridge, upper)):
        start += (first_bridge - start) % 2
        end -= (end - first_bridge) % 2
        if start <= end:
            forbidden.append((start, end, first_bridge % 2))
    for path_id, path in enumerate(paths):
        length = len(path) - 1
        indices = {0, length}
        add_breakpoints(path_id, length, p, positions, endpoints, indices)
        add_breakpoints(path_id, length, q, positions, endpoints, indices)
        for left, right in pairwise(sorted(indices)):
            p_left = distance_on_path(p, path_id, length, left, positions, endpoints)
            p_right = distance_on_path(p, path_id, length, right, positions, endpoints)
            q_left = distance_on_path(q, path_id, length, left, positions, endpoints)
            q_right = distance_on_path(q, path_id, length, right, positions, endpoints)
            p_step, remainder = divmod(p_right - p_left, right - left)
            assert remainder == 0
            q_step, remainder = divmod(q_right - q_left, right - left)
            assert remainder == 0
            if p_step == q_step == 0:
                return None
            if p_step == -q_step and p_step != 0:
                first = -(p_left - q_left + p_step)
                last = -(p_right - q_right - p_step)
                start, end = sorted((first, last))
                forbidden.append((start, end, start % 2))
    return free_difference(lower, upper, forbidden)


def upper_theta_basis(paths):
    a, b, c = [len(path)-1 for path in paths]
    if a % 2 == b % 2 == c % 2:
        return ((0, 0),)
    if a >= 3:
        return ((0, 0), (1, 0), (paths[0][1], 0))
    if a == 2:
        if c >= 4:
            vertices = (0, 1, paths[2][1])
        elif b == 2:
            vertices = (0, paths[0][1], paths[1][1])
        else:
            vertices = (0, paths[1][1], paths[2][1])
        return tuple((vertex, 0) for vertex in vertices)
    if b % 2 == 1 or c % 2 == 1:
        path = paths[1] if b % 2 == 1 else paths[2]
        return ((0, 0), (1, 0), (path[1], 0))
    if (b, c) == (2, 2):
        return ((0, 0), (paths[1][1], 0), (paths[2][1], 0))
    return ((paths[1][1], 0), (paths[2][1], 0))


def theta_basis(paths, heights):
    upper_basis = upper_theta_basis(paths)
    if len(upper_basis) < 3:
        return upper_basis
    positions, endpoints = decode_theta(paths)
    for p, q in combinations(endpoints, 2):
        difference = pair_difference(paths, heights, p, q, positions, endpoints)
        if difference is not None:
            return ((p, max(difference, 0)), (q, max(-difference, 0)))
    return upper_basis


def make_graph(core_edges, heights, random=None):
    adjacency = [[] for _ in heights]
    representatives = {}
    for u, v in core_edges:
        adjacency[u].append(v)
        adjacency[v].append(u)
    for root, height in enumerate(heights):
        previous = root
        representatives[root, 0] = root
        for level in range(1, height + 1):
            vertex = len(adjacency)
            adjacency.append([previous])
            adjacency[previous].append(vertex)
            previous = vertex
            representatives[root, level] = vertex
            if random is not None and random.randrange(4) == 0:
                parent = representatives[root, random.randrange(level)]
                adjacency[parent].append(len(adjacency))
                adjacency.append([parent])
    return adjacency, representatives


def distances(adjacency):
    result = []
    for root in range(len(adjacency)):
        values = [-1] * len(adjacency)
        values[root] = 0
        queue = deque([root])
        while queue:
            vertex = queue.popleft()
            for neighbor in adjacency[vertex]:
                if values[neighbor] == -1:
                    values[neighbor] = values[vertex] + 1
                    queue.append(neighbor)
        result.append(values)
    return result


def is_resolving(edges, matrix, landmarks):
    profiles = [tuple(sorted(row[vertex] for vertex in landmarks)) for row in matrix]
    return all(profiles[u] != profiles[v] for u, v in edges)


def check_case(core_edges, heights, basis, random=None):
    adjacency, representatives = make_graph(core_edges, heights, random)
    edges = [(u, v) for u, row in enumerate(adjacency) for v in row if u < v]
    matrix = distances(adjacency)
    assert is_resolving(edges, matrix, [representatives[landmark] for landmark in basis])
    for size in range(1, len(basis)):
        assert not any(is_resolving(edges, matrix, landmarks)
                       for landmarks in combinations(range(len(adjacency)), size))


def main():
    counts = {1: 0, 2: 0, 3: 0}
    generator = Random(20436)
    for lengths in combinations_with_replacement(range(1, 11), 3):
        if lengths.count(1) > 1:
            continue
        paths = theta_paths(lengths)
        edges = [edge for path in paths for edge in pairwise(path)]
        order = sum(lengths) - 1
        template = [[0] * order, [1] * order]
        template.extend([[generator.randrange(4) for _ in range(order)] for _ in range(5)])
        for heights in template:
            basis = theta_basis(paths, heights)
            check_case(edges, heights, basis, generator)
            counts[len(basis)] += 1

    figure_eights = 0
    for a, b in combinations_with_replacement(range(3, 11), 2):
        paths = ([0, *range(1, a), 0], [0, *range(a, a+b-1), 0])
        edges = [edge for path in paths for edge in pairwise(path)]
        heights = [generator.randrange(4) for _ in range(a+b-1)]
        basis = ((0, 0),) if a % 2 == b % 2 == 0 else ((1, 0), (a, 0))
        check_case(edges, heights, basis, generator)
        figure_eights += 1
    print(f"Theta cases: {sum(counts.values())}; dimensions: {counts}")
    print(f"Figure-eight cases: {figure_eights}")


if __name__ == "__main__":
    main()

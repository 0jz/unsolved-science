"""Exact finite checks for positive-weight metric dimension results."""

from collections import deque
from fractions import Fraction
from itertools import combinations, product


def pairs(vertices):
    return combinations(vertices, 2)


def distances(n, weights):
    beyond_every_simple_path = sum(weights.values()) + 1
    d = [[beyond_every_simple_path] * n for _ in range(n)]
    for vertex in range(n):
        d[vertex][vertex] = 0
    for (u, v), value in weights.items():
        assert value > 0
        d[u][v] = d[v][u] = value
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    return d


def resolves(d, landmarks):
    return all(any(d[s][u] != d[s][v] for s in landmarks)
               for u, v in pairs(range(len(d))))


def minimum_size(distance_tables):
    n = len(distance_tables[0])
    for size in range(n + 1):
        for landmarks in combinations(range(n), size):
            if all(resolves(d, landmarks) for d in distance_tables):
                return size
    raise AssertionError("all vertices resolve")


def component(adjacency, vertices, root):
    queue = deque([root])
    remaining = set(vertices) - {root}
    tree = {}
    distances_from_root = {root: 0}
    while queue:
        parent = queue.popleft()
        for child in sorted(adjacency[parent] & remaining):
            remaining.remove(child)
            queue.append(child)
            tree[tuple(sorted((parent, child)))] = 1
            distances_from_root[child] = distances_from_root[parent] + 1
    return distances_from_root, tree


def witnesses(vertices, adjacency, landmarks):
    for u, v in pairs(sorted(vertices - landmarks)):
        free = sorted(vertices - landmarks - {u, v})
        for labels in product(range(3), repeat=len(free)):
            a = {u} | {vertex for vertex, label in zip(free, labels) if label == 1}
            b = {v} | {vertex for vertex, label in zip(free, labels) if label == 2}
            da, ta = component(adjacency, a, u)
            db, tb = component(adjacency, b, v)
            if set(da) != a or set(db) != b:
                continue
            remaining = vertices - a - b
            weights = ta | tb
            valid = True
            while remaining:
                comp, _ = component(adjacency, remaining, min(remaining))
                remaining.difference_update(comp)
                if not (landmarks & comp.keys()):
                    continue
                for seed in sorted(comp):
                    if adjacency[seed] & a and adjacency[seed] & b:
                        near_a = min(adjacency[seed] & a)
                        near_b = min(adjacency[seed] & b)
                        _, tree = component(adjacency, comp, seed)
                        weights.update(tree)
                        weights[tuple(sorted((seed, near_a)))] = 3 * len(vertices) - da[near_a]
                        weights[tuple(sorted((seed, near_b)))] = 3 * len(vertices) - db[near_b]
                        break
                else:
                    valid = False
                    break
            if valid:
                yield u, v, weights


def check_construction():
    graph_count = witness_count = grid_count = 0
    for n in range(2, 5):
        vertices = set(range(n))
        possible_edges = tuple(pairs(sorted(vertices)))
        for chosen in product((False, True), repeat=len(possible_edges)):
            edges = tuple(edge for edge, keep in zip(possible_edges, chosen) if keep)
            adjacency = [set() for _ in vertices]
            for u, v in edges:
                adjacency[u].add(v)
                adjacency[v].add(u)
            if set(component(adjacency, vertices, 0)[0]) != vertices:
                continue
            graph_count += 1
            can_fail = {}
            for bits in product((False, True), repeat=n):
                landmarks = frozenset(i for i in vertices if bits[i])
                if not landmarks:
                    continue
                can_fail[landmarks] = set()
                for u, v, selected in witnesses(vertices, adjacency, landmarks):
                    weights = dict.fromkeys(edges, 10 * n)
                    weights.update(selected)
                    d = distances(n, weights)
                    assert all(d[s][u] == d[s][v] for s in landmarks)
                    can_fail[landmarks].add((u, v))
                    witness_count += 1

            for lengths in product((1, 2, 3), repeat=len(edges)):
                d = distances(n, dict(zip(edges, lengths)))
                grid_count += 1
                for landmarks, failed_pairs in can_fail.items():
                    for u, v in pairs(sorted(vertices - landmarks)):
                        if all(d[s][u] == d[s][v] for s in landmarks):
                            assert (u, v) in failed_pairs
    print(f"{graph_count} connected graphs, {witness_count} constructed witnesses,"
          f" {grid_count} brute-force positive weightings")


def check_examples():
    path = tuple((i, i + 1) for i in range(1, 4))
    spokes = tuple((0, i) for i in range(1, 5))
    all_edges = path + spokes
    unit = dict.fromkeys(all_edges, 1)
    star_metric = dict.fromkeys(path, 3) | dict.fromkeys(spokes, 1)
    generic = {edge: 1 << i for i, edge in enumerate(all_edges)}
    values = [minimum_size([distances(5, w)]) for w in (unit, star_metric, generic)]
    assert values == [2, 3, 1]
    print("Fan dimensions at unit, heavy-rim and generic weights:", values)

    lengths = (1, 2, 4)
    edges = tuple((0, i) for i in range(1, 4))
    for radius in (Fraction(0), Fraction(1, 2), Fraction(1),
                   Fraction(3, 2), Fraction(2)):
        options = [
            [Fraction(i, 2) for i in range(1, int(2 * (a + radius)) + 1)
             if abs(Fraction(i, 2) - a) <= radius]
            for a in lengths
        ]
        tables = [distances(4, dict(zip(edges, w))) for w in product(*options)]
        optimum = minimum_size(tables)
        alpha = max(
            len(subset) for k in range(len(lengths) + 1)
            for subset in combinations(lengths, k)
            if all(abs(a - b) > 2 * radius for a, b in pairs(subset))
        )
        assert optimum == max(1, len(lengths) - alpha)
        assert optimum == (1 if radius < Fraction(3, 2) else 2)
        print(f"Star robust dimension at radius {radius}: {optimum}")


if __name__ == "__main__":
    check_examples()
    check_construction()

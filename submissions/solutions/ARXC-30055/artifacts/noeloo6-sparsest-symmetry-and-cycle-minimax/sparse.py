"""Exact lower-bound census for the minimum-edge theorem, standard library only."""

from functools import lru_cache
from itertools import combinations, permutations, product


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def adjacency(n, edges):
    rows = [0] * n
    for u, v in edges:
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return tuple(rows)


def relevant_cores(n):
    """Theta or dumbbell/figure-eight cores with two equal odd cycles."""
    for a in range(1, n):
        for b in range(max(a, 2), n):
            for c in range(b, n):
                order = a + b + c - 1
                if order > n:
                    break
                paths, edges, start = [], [], 2
                for length in (a, b, c):
                    path = [0, *range(start, start + length - 1), 1]
                    start += length - 1
                    edges.extend(zip(path, path[1:]))
                    paths.append(set(path))
                cycles = [p | q for p, q in combinations(paths, 2) if len(p | q) % 2]
                if len(cycles) == 2 and len(cycles[0]) == len(cycles[1]):
                    yield adjacency(order, edges), cycles
    for length in range(3, n + 1, 2):
        for distance in range(n):
            order = 2 * length + distance - 1
            if order > n:
                break
            left = list(range(length))
            if distance:
                right = list(range(length, 2 * length))
                bridge = [0, *range(2 * length, order), length]
            else:
                right = [0, *range(length, order)]
                bridge = [0]
            edges = list(zip(bridge, bridge[1:]))
            for cycle in (left, right):
                edges.extend(zip(cycle, cycle[1:] + cycle[:1]))
            yield adjacency(order, edges), (set(left), set(right))


def add_leaves(rows, n):
    if len(rows) == n:
        yield rows
        return
    k = len(rows)
    for parent in range(k):
        child = list(rows)
        child[parent] |= 1 << k
        child.append(1 << parent)
        yield from add_leaves(tuple(child), n)


def matching_counts(rows, subset):
    @lru_cache(None)
    def counts(mask):
        if not mask:
            return (1,)
        bit = mask & -mask
        v = bit.bit_length() - 1
        rest = mask ^ bit
        result = list(counts(rest))
        result.extend([0] * (mask.bit_count() // 2 + 1 - len(result)))
        for u in vertices(rows[v] & rest):
            for k, count in enumerate(counts(rest ^ (1 << u))):
                result[k + 1] += count
        return tuple(result)
    return counts(subset)


def exchanges(rows, left, right):
    n = len(rows)
    colors = [(row.bit_count(), i in left, i in right) for i, row in enumerate(rows)]
    possible = [[j for j in range(n) if colors[j] == (degree, b, a)]
                for degree, a, b in colors]
    order = sorted(range(n), key=lambda i: (len(possible[i]), -rows[i].bit_count()))
    image = {}

    def extend(depth, used):
        if depth == n:
            return True
        i = order[depth]
        for j in possible[i]:
            if j in used:
                continue
            if any(((rows[i] >> u) ^ (rows[j] >> v)) & 1 for u, v in image.items()):
                continue
            image[i] = j
            if extend(depth + 1, used | {j}):
                return True
            del image[i]
        return False

    return extend(0, set())


def check_exception(n):
    full = (1 << n) - 1
    count = 0
    for core, (left, right) in relevant_cores(n):
        after_left = full ^ sum(1 << i for i in left)
        after_right = full ^ sum(1 << i for i in right)
        for rows in add_leaves(core, n):
            count += 1
            if matching_counts(rows, after_left) == matching_counts(rows, after_right):
                assert exchanges(rows, left, right)
    return count


def signatures(rows):
    """Normalize a spanning tree to all positive signs. Skip disconnected graphs."""
    n = len(rows)
    seen, todo, tree = {0}, [0], set()
    while todo:
        i = todo.pop()
        for j in vertices(rows[i]):
            if j not in seen:
                seen.add(j)
                todo.append(j)
                tree.add(tuple(sorted((i, j))))
    if len(seen) < n:
        return
    chords = [(i, j) for i, row in enumerate(rows) for j in vertices(row)
              if i < j and (i, j) not in tree]
    for mask in range(1 << len(chords)):
        negative = {edge for k, edge in enumerate(chords) if mask >> k & 1}
        yield [[0 if not (rows[i] >> j & 1) else -1 if tuple(sorted((i, j))) in negative else 1
                for j in range(n)] for i in range(n)]


def odd_traces_vanish(matrix):
    n = len(matrix)
    power = matrix
    for k in range(1, n + 1):
        if k % 2 and sum(power[i][i] for i in range(n)):
            return False
        power = [[sum(a*b for a, b in zip(row, col)) for col in matrix] for row in power]
    return True


def reverses(matrix, image):
    """Propagate a possible diagonal switching after the given automorphism."""
    signs, todo = {0: 1}, [0]
    while todo:
        i = todo.pop()
        for j, a in enumerate(matrix[i]):
            if a:
                value = -a * matrix[image[i]][image[j]] * signs[i]
                if j in signs and signs[j] != value:
                    return False
                if j not in signs:
                    signs[j] = value
                    todo.append(j)
    return True


def automorphisms(rows):
    n = len(rows)
    degree_classes = {}
    for i, row in enumerate(rows):
        degree_classes.setdefault(row.bit_count(), []).append(i)
    cells = list(degree_classes.values())
    domain = [i for cell in cells for i in cell]
    for choice in product(*(permutations(cell) for cell in cells)):
        image = dict(zip(domain, [v for cell in choice for v in cell]))
        if all(((rows[i] >> j) ^ (rows[image[i]] >> image[j])) & 1 == 0
               for i in range(n) for j in range(i)):
            yield tuple(image[i] for i in range(n))


def check_small(n):
    edges = list(combinations(range(n), 2))
    checked = 0
    for mask in range(1 << len(edges)):
        rows = adjacency(n, [e for k, e in enumerate(edges) if mask >> k & 1])
        autos = None
        for matrix in signatures(rows):
            checked += 1
            if odd_traces_vanish(matrix):
                if autos is None:
                    autos = tuple(automorphisms(rows))
                assert any(reverses(matrix, p) for p in autos)
    return checked


if __name__ == '__main__':
    for order in range(1, 6):
        print(f'Order {order}: {check_small(order)} labeled normalized signatures')
    for order, expected in [(6, 27), (7, 164), (9, 9211)]:
        assert check_exception(order) == expected
        print(f'Order {order}: all {expected} eligible core attachment histories excluded')

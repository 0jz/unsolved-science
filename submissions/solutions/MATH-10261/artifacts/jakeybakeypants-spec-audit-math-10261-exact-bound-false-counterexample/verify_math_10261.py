from collections import Counter
from graphlib import CycleError, TopologicalSorter
from itertools import combinations, permutations


def word_certificate(n, edges, colors):
    nodes = [(v, i) for v in range(n) for i in range(2)]
    arcs = [((v, 0), (v, 1)) for v in range(n)]
    for u, v in sorted(edges):
        assert colors[u] != colors[v]
        if colors[u] > colors[v]:
            u, v = v, u
        chain = [(u, 0), (v, 0), (u, 1), (v, 1)]
        arcs.extend(zip(chain, chain[1:]))
    word = []
    for u, v in combinations(range(n), 2):
        if (u, v) in edges:
            continue
        for order in permutations(((u, 0), (u, 1), (v, 0), (v, 1))):
            if order[0][0] == order[2][0]:
                continue
            dag = TopologicalSorter()
            for node in nodes:
                dag.add(node)
            for a, b in arcs:
                dag.add(b, a)
            for a, b in zip(order, order[1:]):
                dag.add(b, a)
            try:
                block = tuple(dag.static_order())
            except CycleError:
                continue
            word.extend(x for x, _ in block)
            break
        else:
            raise AssertionError('No separating block')
    return word


def check_word(n, edges, word):
    counts = Counter(word)
    assert set(counts) == set(range(n)) and len(set(counts.values())) == 1
    for u, v in combinations(range(n), 2):
        projection = [x for x in word if x == u or x == v]
        alternating = all(a != b for a, b in zip(projection, projection[1:]))
        assert alternating == ((u, v) in edges)
    return counts[0]


# The cube: bit strings joined when exactly one bit changes.
steps = (1, 2, 4)
vertices = range(8)
edges = {p for p in combinations(vertices, 2) if (p[0] ^ p[1]) in steps}
edge_list = sorted(edges)
line_edges = {(i, j) for i, j in combinations(range(len(edge_list)), 2)
              if set(edge_list[i]).intersection(edge_list[j])}

# In a circular double-occurrence word, the two entries for 0 split the
# circle into arcs. Each neighbor of 0 has one entry on each arc. The
# neighbors are pairwise nonadjacent, so the two arc orders are reverses.
# A nonneighbor of 0 has both entries on one arc, and its neighbors among
# the three marked entries on that arc must form a contiguous interval.
assert {v for u, v in edges if u == 0} == set(steps)
assert all(p not in edges for p in combinations(steps, 2))
pairs = []
for x in (3, 5, 6):
    assert (0, x) not in edges
    pair = {v for v in steps if tuple(sorted((v, x))) in edges}
    assert len(pair) == 2
    pairs.append(pair)
orders = list(permutations(steps))
excluded = sum(any(pair == {order[0], order[2]} for pair in pairs) for order in orders)
assert excluded == len(orders) == 6

cube_word = word_certificate(8, edges, [v.bit_count() % 2 for v in vertices])
line_word = word_certificate(12, line_edges, [u ^ v for u, v in edge_list])
k_cube = check_word(8, edges, cube_word)
k_line = check_word(12, line_edges, line_word)
assert (k_cube, k_line) == (32, 84)
print(f'Cube: {len(edges)} edges, {excluded}/{len(orders)} possible arc orders excluded; no 2-uniform representation.')
print(f'Cube: exact {k_cube}-uniform witness, {len(cube_word)} symbols, all 28 vertex pairs checked.')
print(f'Line graph: {len(line_edges)} edges, exact {k_line}-uniform witness, {len(line_word)} symbols, all 66 vertex pairs checked.')
print('Using exact 2-uniform nonexistence for the input would certify a false counterexample: the input itself has a word representation.')

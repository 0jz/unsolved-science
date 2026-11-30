"""Independent exact calculations for the signed-graph witnesses."""

import argparse
from hashlib import sha256
from pathlib import Path
from fractions import Fraction
from itertools import product
from math import isqrt

from sparse import (adjacency, automorphisms, exchanges, matching_counts, odd_traces_vanish,
                    reverses, signatures, vertices)


def characteristic(matrix):
    n = len(matrix)
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    coefficients, traces = [1], []
    for k in range(1, n + 1):
        power = [[sum(a*b for a, b in zip(row, col)) for col in matrix] for row in power]
        traces.append(sum(power[i][i] for i in range(n)))
        total = sum(a*b for a, b in zip(coefficients, reversed(traces)))
        assert total % k == 0
        coefficients.append(-total // k)
    return coefficients


def matrix_from_edges(n, signed_edges):
    result = [[0] * n for _ in range(n)]
    for u, v, s in signed_edges:
        result[u][v] = result[v][u] = s
    return result


def signed_triangles(parents, signs):
    edges = []
    for i, (p, s) in enumerate(zip(parents, signs)):
        a, b = 2*i+1, 2*i+2
        edges.extend([(p, a, 1), (a, b, 1), (b, p, s)])
    return matrix_from_edges(2*len(parents)+1, edges)


def shifted_minors(matrix, direction, numerator, denominator):
    values = []
    for k in range(1, len(matrix) + 1):
        sub = [[direction*t for t in row[:k]] for row in matrix[:k]]
        values.append(sum(c * numerator**(k-j) * denominator**j
                          for j, c in enumerate(characteristic(sub))))
    return values


def sqrt_bounds(x):
    scale = 10**8
    lower = isqrt(x.numerator * scale**2 // x.denominator)
    return Fraction(lower, scale), Fraction(lower + 1, scale)


def check_books():
    bad = []
    for m in range(2, 18):
        a, b = sqrt_bounds(Fraction(1 + 4*(m + m%2)))
        low, high = (1+a)/2, (1+b)/2
        c, d = sqrt_bounds(Fraction(1+8*m))
        target_low = 2*sqrt_bounds((c-1)/2)[0]
        target_high = 2*sqrt_bounds((d-1)/2)[1]
        if low > target_high:
            bad.append(m)
        else:
            assert high < target_low
    assert bad == [15, 17]


def check_extremal_graphs():
    base = matrix_from_edges(6, [(0,4,1),(0,5,1),(1,5,1),(2,3,1),(3,5,1),(4,5,1),
                                 (1,2,-1),(3,4,-1)])
    assert characteristic(base) == [1,0,-8,0,17,0,-9]
    deleted = [[v for j,v in enumerate(row) if j != 2] for i,row in enumerate(base) if i != 2]
    assert characteristic(deleted) == [1,0,-6,0,6,0]
    rows = tuple(sum(1 << j for j,v in enumerate(row) if v) for row in base)
    assert not any(reverses(base, p) for p in automorphisms(rows))
    bow = [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(0,6),(4,7)]
    theta = [(0,2),(2,1),(0,3),(3,4),(4,1),(0,5),(5,6),(6,1),(3,7),(6,8)]
    examples = [(8, bow, {0,1,2}, {3,4,5})]
    for h in range(1, 6):
        tail = [0, *range(9, 9+h)]
        examples.append((9+h, theta+list(zip(tail, tail[1:])), {0,1,2,3,4}, {0,1,2,5,6}))
    for n, edges, left, right in examples:
        rows = adjacency(n, edges)
        def counts_without(cycle):
            return matching_counts(rows, ((1 << n)-1) ^ sum(1 << i for i in cycle))
        assert counts_without(left) == counts_without(right)
        assert not exchanges(rows, left, right)


def check_seidel():
    parts = [0] + [1]*5 + [2]*5 + [3]*4
    for i in range(15):
        for j in range(15):
            edge = tuple(sorted((parts[i],parts[j]))) in {(0,1),(0,3),(2,3)}
            switched = edge ^ (i < 6) ^ (j < 6)
            assert switched == (parts[i]%3 != parts[j]%3)


def check_minimax():
    for signs in product([-1,1], repeat=3):
        matrix = signed_triangles([0,0,1,2], [1,*signs])
        if signs == (-1,-1,-1):
            assert all(min(shifted_minors(matrix, d, 8, 3)) > 0 for d in [-1,1])
        else:
            assert min(shifted_minors(matrix, 1, 8, 3)) < 0
    chain = [0,2,4,6]
    alternate = signed_triangles(chain, [1,-1,1,-1])
    clustered = signed_triangles(chain, [1,1,-1,-1])
    assert min(shifted_minors(alternate, 1, 13, 5)) > 0
    assert min(shifted_minors(alternate, -1, 13, 5)) > 0
    assert shifted_minors(clustered, 1, 13, 5)[-1] == -269036352


def check_catalog(path):
    data = Path(path).read_bytes()
    assert sha256(data).hexdigest() == 'cbebf320a2ab7f39c018bed0316d43a7653e8a89c8ab26b1638d736023090215'
    graphs, bipartite, tested, symmetric = 0, 0, 0, 0
    for line in data.splitlines():
        if line[0] - 63 != 9:
            continue
        bits = ''.join(format(v - 63, '06b') for v in line[1:])
        pairs = ((i, j) for j in range(1, 9) for i in range(j))
        edges = [e for e, value in zip(pairs, bits) if value == '1']
        assert len(edges) == 10
        graphs += 1
        rows = adjacency(9, edges)
        colors, todo = {0: 0}, [0]
        while todo:
            i = todo.pop()
            for j in vertices(rows[i]):
                if j not in colors:
                    colors[j] = 1 - colors[i]
                    todo.append(j)
        if all(colors[i] != colors[j] for i, j in edges):
            bipartite += 1
            continue
        autos = None
        for matrix in signatures(rows):
            tested += 1
            if odd_traces_vanish(matrix):
                symmetric += 1
                if autos is None:
                    autos = list(automorphisms(rows))
                assert any(reverses(matrix, image) for image in autos)
    assert (graphs, bipartite, tested, symmetric) == (797, 130, 2668, 204)
    print('Independent nine-vertex graph6 census passed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--catalog', help='Path to McKay’s ge10c.g6 for the independent census')
    args = parser.parse_args()
    if args.catalog:
        check_catalog(args.catalog)
    check_books()
    check_extremal_graphs()
    check_seidel()
    check_minimax()
    print('Exact graph witnesses, book thresholds, cycle minima and regular switch passed.')

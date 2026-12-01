def degree_vector(n, edges):
    degrees = [0] * n
    for u, v in edges:
        degrees[u] += 1
        degrees[v] += 1
    return degrees


def neighbors(vertices, edges):
    result = set()
    for u, v in edges:
        if u in vertices:
            result.add(v)
        if v in vertices:
            result.add(u)
    return result


def connected(n, edges):
    seen = {0}
    while True:
        expanded = seen | neighbors(seen, edges)
        if expanded == seen:
            return len(seen) == n
        seen = expanded


def demonstrate(m):
    n = 2 * m + 2
    left = set(range(m))
    right = set(range(m, n))
    bad = {(u, v) for u in left for v in right}
    good = (bad - {(0, m), (1, m + 1)}) | {(0, 1), (m, m + 1)}
    assert connected(n, bad) and connected(n, good)
    assert len(bad) == len(good) == m * (m + 2)
    assert degree_vector(n, bad) == degree_vector(n, good)
    assert degree_vector(n, bad) == [m + 2] * m + [m] * (m + 2)

    # All listed edges have weight one; all other edges have weight zero.
    witness = {(u, m + 2 + u) for u in left} | {(m, m + 1)}
    residual = max(abs(d - 1) for d in degree_vector(n, witness))
    assert residual == 0 and witness <= good
    assert witness - bad == {(m, m + 1)}

    # Every edge meeting the independent set spends capacity at its neighbors.
    adjacent = neighbors(right, bad)
    assert adjacent == left and adjacent.isdisjoint(right)
    demand, capacity = len(right), len(adjacent)
    assert demand - capacity == 2
    print(f'n={n}, edges={len(bad)}, minimum degree={m}: identical labeled degree vectors')
    print(f'  Same exact degree residual on either graph: {residual}')
    print(f'  Witness edges absent: good={len(witness - good)}, bad={len(witness - bad)}')
    print(f'  Good graph: fractional 1-factor certified; bad graph: impossible ({demand} demand > {capacity} capacity)')


if __name__ == '__main__':
    for m in (2, 8, 128):
        demonstrate(m)

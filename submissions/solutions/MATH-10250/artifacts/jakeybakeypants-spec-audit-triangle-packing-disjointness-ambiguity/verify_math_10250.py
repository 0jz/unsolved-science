from itertools import combinations


def main():
    # Three triangles sharing vertex 0 and no edges.
    vertices = range(7)
    edges = frozenset((u, v) for i in (1, 3, 5)
                      for u, v in ((0, i), (0, i + 1), (i, i + 1)))
    triangles = []
    for triple in combinations(vertices, 3):
        triangle_edges = frozenset(combinations(triple, 2))
        if triangle_edges <= edges:
            triangles.append((frozenset(triple), triangle_edges))

    def packing_number(index):
        return max(k for k in range(len(triangles) + 1)
                   if any(all(a[index].isdisjoint(b[index])
                              for a, b in combinations(pack, 2))
                          for pack in combinations(triangles, k)))

    nu_vertex = packing_number(0)
    nu_edge = packing_number(1)
    tested = [0] * (len(edges) + 1)
    covers = [0] * (len(edges) + 1)
    for k in range(len(edges) + 1):
        for subset in combinations(sorted(edges), k):
            tested[k] += 1
            candidate = frozenset(subset)
            covers[k] += all(not candidate.isdisjoint(t[1]) for t in triangles)
    tau = next(k for k, count in enumerate(covers) if count)
    budget = 2 * nu_vertex
    assert (len(triangles), nu_vertex, nu_edge, tau) == (3, 1, 3, 3)
    assert sum(tested[:budget + 1]) == 46 and sum(covers[:budget + 1]) == 0
    print(f'triangles={len(triangles)}, vertex packing={nu_vertex}, edge packing={nu_edge}, minimum edge cover of triangles={tau}')
    print(f'Vertex-disjoint reading: tau={tau} > 2*nu={budget}; 0 of 46 edge sets within budget hit every triangle.')
    print(f'Edge-disjoint reading: tau={tau} <= 2*nu={2 * nu_edge}; the same graph is not a counterexample.')


if __name__ == '__main__':
    main()

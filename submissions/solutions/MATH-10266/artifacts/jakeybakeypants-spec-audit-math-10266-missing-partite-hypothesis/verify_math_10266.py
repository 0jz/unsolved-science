from itertools import combinations, product


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def exact_parameters(vertices, edges):
    matching = max(
        len(selection)
        for selection in subsets(edges)
        if len(set().union(*selection)) == sum(map(len, selection))
    )
    transversal = next(
        len(selection)
        for selection in subsets(vertices)
        if all(edge.intersection(selection) for edge in edges)
    )
    return matching, transversal


def is_tripartite(edges, part_of):
    return all(len({part_of[vertex] for vertex in edge}) == 3 for edge in edges)


def main():
    vertices = tuple(range(7))
    fano = tuple(frozenset((i, (i + 1) % 7, (i + 3) % 7)) for i in vertices)
    matching, transversal = exact_parameters(vertices, fano)
    assert (matching, transversal) == (1, 3)
    assert transversal > 2 * matching
    colorings_checked = 0
    valid_colorings = 0
    for colors in product(range(3), repeat=len(vertices)):
        colorings_checked += 1
        valid_colorings += is_tripartite(fano, dict(zip(vertices, colors, strict=True)))
    assert (colorings_checked, valid_colorings) == (2187, 0)
    print(f'Fano plane: 7 vertices, 7 triples, nu={matching}, tau={transversal}, 2*nu={2 * matching}')
    print(f'Fano plane: {valid_colorings} valid tripartitions among {colorings_checked} vertex assignments')

    # The three lines through vertex zero give the three parts after its removal.
    parts = tuple(edge - {0} for edge in fano if 0 in edge)
    reduced_vertices = tuple(vertex for vertex in vertices if vertex != 0)
    part_of = {vertex: index for index, part in enumerate(parts) for vertex in part}
    assert len(parts) == 3 and all(len(part) == 2 for part in parts)
    assert set(part_of) == set(reduced_vertices)
    truncated = tuple(edge for edge in fano if 0 not in edge)
    assert is_tripartite(truncated, part_of)
    matching, transversal = exact_parameters(reduced_vertices, truncated)
    assert (matching, transversal) == (1, 2)
    print(f'Truncated Fano plane: 6 vertices, 4 triples, valid tripartition, nu={matching}, tau={transversal}')

    possible_edges = tuple(frozenset(edge) for edge in product(*parts))
    checked = 0
    for edges in subsets(possible_edges):
        assert is_tripartite(edges, part_of)
        matching, transversal = exact_parameters(reduced_vertices, edges)
        assert transversal <= 2 * matching
        checked += 1
    assert checked == 256
    print(f'Exact bounded check: {checked}/{checked} edge families satisfy the bound with part sizes (2, 2, 2)')


if __name__ == '__main__':
    main()

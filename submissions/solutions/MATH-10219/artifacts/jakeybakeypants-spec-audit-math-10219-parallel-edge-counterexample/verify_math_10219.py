from itertools import combinations


def main():
    vertices = range(3)
    edges = [pair for pair in combinations(vertices, 2) for _ in range(3)]
    max_degree = max(sum(vertex in edge for edge in edges) for vertex in vertices)
    edge_conflicts = [
        (i, j)
        for i, j in combinations(range(len(edges)), 2)
        if set(edges[i]).intersection(edges[j])
    ]
    assert len(edge_conflicts) == len(edges) * (len(edges) - 1) // 2 == 36
    lower_bound = len(edges)

    edge_colors = list(range(len(edges)))
    vertex_colors = [
        next(edge_colors[i] for i, edge in enumerate(edges) if vertex not in edge)
        for vertex in vertices
    ]
    assert all(edge_colors[i] != edge_colors[j] for i, j in edge_conflicts)
    assert all(vertex_colors[u] != vertex_colors[v] for u, v in edges)
    assert all(vertex_colors[v] != edge_colors[i] for i, edge in enumerate(edges) for v in edge)
    upper_bound = len(set(edge_colors + vertex_colors))
    assert lower_bound == upper_bound == 9
    claimed_bound = max_degree + 2
    assert max_degree == 6 and claimed_bound == 8

    print(f'All {len(edge_conflicts)} edge pairs share an endpoint, forcing {lower_bound} colors.')
    print(f'A valid total coloring uses {upper_bound} colors, so the total chromatic number is exactly {upper_bound}.')
    print(f'Maximum degree = {max_degree}. Claimed bound = {claimed_bound}. Excess = {lower_bound - claimed_bound}.')


if __name__ == '__main__':
    main()

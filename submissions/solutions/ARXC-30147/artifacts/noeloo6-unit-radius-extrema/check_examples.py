"""Exact checks of matching-center certificates, in half-edge length units."""
from collections import deque
from itertools import combinations


def distances(graph, source):
    result = {source: 0}
    queue = deque([source])
    while queue:
        current = queue.popleft()
        for neighbor in graph[current]:
            if neighbor not in result:
                result[neighbor] = result[current] + 1
                queue.append(neighbor)
    return result


def check_complete_graph(n):
    edges = list(combinations(range(n), 2))
    graph = {v: [] for v in range(n)}
    for edge in edges:
        a, b = edge
        graph[edge] = [a, b]
        graph[a].append(edge)
        graph[b].append(edge)

    matching = [(i, i + 1) for i in range(0, n - 1, 2)]
    centers = matching + ([n - 1] if n % 2 else [])
    center_distances = {c: distances(graph, c) for c in centers}
    assert len(centers) == (n + 1) // 2
    assert len(matching) == n // 2
    assert all(center_distances[a][b] == 4 for a, b in combinations(matching, 2))

    # Each half-edge has length 1 and contains no center in its interior.
    # Paths enter through one endpoint. The two intervals covered from those
    # endpoints have these exact lengths, clipped to the half-edge.
    nearest = {x: min(d[x] for d in center_distances.values()) for x in graph}
    for edge in edges:
        for vertex in edge:
            covered = sum(max(0, min(1, 2 - nearest[x])) for x in (vertex, edge))
            assert covered >= 1
    assert n - 1 <= 2 * len(centers) - 1
    if n % 2 == 0:
        assert n - 1 == 2 * len(centers) - 1


if __name__ == "__main__":
    for order in range(2, 16):
        check_complete_graph(order)
    print("K2 through K15: all full-edge covers and distance-two packings verified")

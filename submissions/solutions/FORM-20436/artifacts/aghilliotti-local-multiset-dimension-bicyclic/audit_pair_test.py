from collections import deque
from itertools import combinations
from random import Random
from verify import decode_theta, pair_difference, theta_paths
rng = Random(42360)
tests = 0

for _ in range(150):
    lengths = sorted(rng.randint(1, 55) for _ in range(3))
    if lengths[1] == 1:
        lengths[1] = 2
        lengths[2] = max(2, lengths[2])
    paths = theta_paths(lengths)
    vertices = sum(lengths) - 1
    edges = [(left, right) for path in paths for left, right in zip(path, path[1:])]
    graph = [[] for _ in range(vertices)]
    for left, right in edges:
        graph[left].append(right)
        graph[right].append(left)
    dist = []
    for root in range(vertices):
        row = [-1] * vertices
        row[root] = 0
        queue = deque([root])
        while queue:
            vertex = queue.popleft()
            for neighbor in graph[vertex]:
                if row[neighbor] == -1:
                    row[neighbor] = row[vertex] + 1
                    queue.append(neighbor)
        dist.append(row)
    heights = [rng.randint(0, 40) for _ in range(vertices)]
    positions, endpoints = decode_theta(paths)
    pairs = list(combinations(range(vertices), 2))
    for p, q in rng.sample(pairs, min(len(pairs), 50)):
        valid = set()
        for k in range(-heights[q], heights[p] + 1):
            s, t = max(0, k), max(0, -k)
            if any(j < s and s - t == dist[p][q] + 2*j + 1 for j in range(s)):
                continue
            if any(j < t and t - s == dist[p][q] + 2*j + 1 for j in range(t)):
                continue
            if all(
                sorted((dist[p][u] + s, dist[q][u] + t)) != sorted((dist[p][v] + s, dist[q][v] + t))
                for u, v in edges
            ):
                valid.add(k)
        trial = pair_difference(paths, heights, p, q, positions, endpoints)
        assert trial in valid if valid else trial is None
        tests += 1

print(f"Checked {tests} projected pairs against independent BFS and every feasible offset.")

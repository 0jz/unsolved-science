"""Check the double-star reduction for Euler Sombor ranks at diameter three."""

import argparse
from collections import Counter, deque
from itertools import product
import json
from heapq import heapify, heappop, heappush
from math import isqrt
from urllib.request import urlopen

DOI = "10.1007/s12190-026-02879-9"


def crossref_check():
    with urlopen(f"https://api.crossref.org/works/{DOI}", timeout=20) as response:
        work = json.load(response)["message"]
    title = work["title"][0]
    assert work["DOI"].lower() == DOI
    assert "euler sombor index for trees with given diameter" in title.lower()
    print("Crossref verified:", title)


def prufer_edges(n, word):
    degree = [1] * n
    for vertex in word:
        degree[vertex] += 1
    leaves = [vertex for vertex in range(n) if degree[vertex] == 1]
    heapify(leaves)
    for vertex in word:
        leaf = heappop(leaves)
        yield leaf, vertex
        degree[vertex] -= 1
        if degree[vertex] == 1:
            heappush(leaves, vertex)
    yield tuple(leaves)


def diameter(adjacency):
    longest = 0
    for start in range(len(adjacency)):
        queue = deque([(start, -1, 0)])
        while queue:
            vertex, parent, distance = queue.popleft()
            longest = max(longest, distance)
            for neighbor in adjacency[vertex]:
                if neighbor != parent:
                    queue.append((neighbor, vertex, distance + 1))
    return longest


def signature(a, b):
    x, y = a + 1, b + 1
    terms = Counter()
    terms[x * x + x + 1] += a
    terms[y * y + y + 1] += b
    terms[x * x + x * y + y * y] += 1
    return terms


def verify_classification(n):
    seen = set()
    for word in product(range(n), repeat=n - 2):
        edges = list(prufer_edges(n, word))
        adjacency = [[] for _ in range(n)]
        for u, v in edges:
            adjacency[u].append(v)
            adjacency[v].append(u)
        if diameter(adjacency) != 3:
            continue
        degrees = [len(neighbors) for neighbors in adjacency]
        a, b = sorted(d - 1 for d in degrees if d > 1)
        assert a >= 1 and a + b == n - 2
        terms = Counter(degrees[u] ** 2 + degrees[u] * degrees[v] + degrees[v] ** 2
                        for u, v in edges)
        assert terms == signature(a, b)
        seen.add((a, b))
    assert seen == {(a, n - 2 - a) for a in range(1, n // 2)}


def score_bounds(terms):
    """Return certified integer lower and upper bounds on a scaled score."""
    scale = 10**8
    lower = 0
    upper = 0
    for radicand, count in terms.items():
        square = radicand * scale**2
        floor = isqrt(square)
        lower += count * floor
        upper += count * (floor + (floor**2 != square))
    return lower, upper


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    if not args.offline:
        crossref_check()

    for n in range(4, 8):
        verify_classification(n)
    for n in range(4, 81):
        bounds = [score_bounds(signature(a, n - 2 - a)) for a in range(1, n // 2)]
        for less_balanced, more_balanced in zip(bounds, bounds[1:]):
            assert more_balanced[1] < less_balanced[0], n
    print("[PASS] all labeled trees for n=4..7 and exact score ordering for n=4..80")


if __name__ == "__main__":
    main()

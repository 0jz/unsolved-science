"""Exact checks for the defective coloring sum in a two-colorable slice."""

import argparse
from functools import lru_cache
from itertools import combinations
import json
from urllib.request import urlopen

SOURCE = "W2741785956"


def openalex_check():
    with urlopen(f"https://api.openalex.org/works/{SOURCE}", timeout=20) as response:
        work = json.load(response)
    assert work["id"].endswith("/" + SOURCE)
    title = " ".join(work["display_name"].lower().split())
    assert title == "an open problem on k-defective colourings of triangle-free graphs and their complements"
    print("OpenAlex verified:", work["display_name"])


def from_edges(n, edges):
    adjacency = [0] * n
    for u, v in edges:
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u
    return adjacency


def defective_number(adjacency, k):
    n = len(adjacency)
    valid = tuple(all(not (subset >> v & 1) or (adjacency[v] & subset).bit_count() <= k
                      for v in range(n)) for subset in range(1 << n))

    @lru_cache
    def count(remaining):
        if valid[remaining]:
            return int(bool(remaining))
        first = remaining & -remaining
        rest = remaining ^ first
        best = n
        extra = rest
        while True:
            part = first | extra
            if valid[part]:
                best = min(best, 1 + count(remaining ^ part))
            if extra == 0:
                return best
            extra = (extra - 1) & rest

    return count((1 << n) - 1)


def complement(adjacency):
    full = (1 << len(adjacency)) - 1
    return [full ^ ((1 << v) | neighbors) for v, neighbors in enumerate(adjacency)]


def formula(n, k):
    if n <= k + 1:
        return 2
    return 2 + (n - 1 + k) // (k + 1)


def triangle_free(adjacency):
    return all(not (adjacency[u] & adjacency[v])
               for u, v in combinations(range(len(adjacency)), 2) if adjacency[u] >> v & 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    if not args.offline:
        openalex_check()

    for n in range(1, 7):
        stars = from_edges(n, [(0, v) for v in range(1, n)])
        for k in range(n + 1):
            assert defective_number(stars, k) + defective_number(complement(stars), k) == formula(n, k)
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            graph = from_edges(n, [edge for i, edge in enumerate(pairs) if mask >> i & 1])
            if not triangle_free(graph):
                continue
            for k in range(n):
                colors = defective_number(graph, k)
                if n <= 3 * k + 4:
                    assert colors <= 2
                if colors <= 2:
                    assert colors + defective_number(complement(graph), k) <= formula(n, k)
    print("[PASS] All labeled triangle-free graphs through six vertices, plus star equality witnesses")


if __name__ == "__main__":
    main()

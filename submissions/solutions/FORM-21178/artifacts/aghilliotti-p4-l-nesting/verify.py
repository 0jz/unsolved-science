"""Verify the paired path and star designs by counting actual labeled edges."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

ORDERS = (10, 12, 14, 16, 20, 22, 28, 34)


def check(witness):
    n = witness["n"]
    d = witness["d"]
    base_blocks = witness["blocks"]
    assert d > 0 and n % d in (0, 1)
    assert d * len(base_blocks) == n * (n - 1) // 2
    cycle_vertices = n // d * d

    def shift(v, t):
        return v if v >= cycle_vertices else v // d * d + (v % d + t) % d

    def edge(u, v):
        return tuple(sorted((u, v)))

    path_counts, star_counts = Counter(), Counter()
    seen_paths, seen_stars = set(), set()
    for block in base_blocks:
        assert len(set(block)) == len(block) == 5
        assert all(type(v) is int and 0 <= v < n for v in block)
        for t in range(d):
            c, a, b, e, f = (shift(v, t) for v in block)
            path = tuple(sorted((edge(a, b), edge(b, e), edge(e, f))))
            star = tuple(sorted(edge(c, v) for v in (a, b, e, f)))
            assert path not in seen_paths, (n, "repeated path", path)
            assert star not in seen_stars, (n, "repeated star", star)
            seen_paths.add(path)
            seen_stars.add(star)
            path_counts.update(path)
            star_counts.update(star)

    edges = tuple(combinations(range(n), 2))
    assert path_counts == dict.fromkeys(edges, 3), (n, "path edge multiplicities")
    assert star_counts == dict.fromkeys(edges, 4), (n, "star edge multiplicities")
    print(f"{n},{d},{len(base_blocks)},{len(seen_paths)},3,4")


def main():
    with Path(__file__).with_name("blocks.json").open() as source:
        witnesses = json.load(source)
    assert tuple(witness["n"] for witness in witnesses) == ORDERS
    print("order,cycle_length,base_blocks,developed_blocks,path_index,star_index")
    for witness in witnesses:
        check(witness)


if __name__ == "__main__":
    main()

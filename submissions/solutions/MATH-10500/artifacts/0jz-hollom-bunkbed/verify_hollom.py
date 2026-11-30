#!/usr/bin/env python3
"""Exact check of Hollom's alternative bunkbed hypergraph counterexample.

Hyperedges and transversal set are taken from Gladkov–Pak–Zimin arXiv:2410.02545
§3.1 (order ◃ on the red path). Lemma 3.1 / Hollom Claim 5.1:

  P_alt[u1 ↔ u10'] = 13/64
  P_alt[u1 ↔ u10 ] = 12/64

We enumerate all 2^6 = 64 equally likely alternative configurations and compute
connection probabilities by exact BFS. This is the hand-checkable core that the
7222-vertex planar graph counterexample builds on (gadget substitution).
"""
from __future__ import annotations

import json
from collections import deque
from pathlib import Path

HYPEREDGES = [
    (1, 2, 3),
    (3, 6, 9),
    (5, 6, 7),
    (2, 4, 5),
    (4, 7, 8),
    (8, 9, 10),
]
T = {2, 7, 9}


def neighbors_from_hyperedge(e: tuple[int, int, int], prime: bool) -> list[tuple[str, str]]:
    a, b, c = e
    tag = "'" if prime else ""
    verts = [f"u{a}{tag}", f"u{b}{tag}", f"u{c}{tag}"]
    return [(verts[i], verts[j]) for i in range(3) for j in range(i + 1, 3)]


def connected(keep_bottom: tuple[bool, ...], src: str, dst: str) -> bool:
    adj: dict[str, set[str]] = {}

    def add(u: str, v: str) -> None:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)

    for i, e in enumerate(HYPEREDGES):
        if keep_bottom[i]:
            for u, v in neighbors_from_hyperedge(e, prime=False):
                add(u, v)
        else:
            for u, v in neighbors_from_hyperedge(e, prime=True):
                add(u, v)

    # posts always present
    for t in T:
        add(f"u{t}", f"u{t}'")

    if src not in adj:
        return src == dst
    seen = {src}
    q = deque([src])
    while q:
        x = q.popleft()
        if x == dst:
            return True
        for y in adj.get(x, ()):
            if y not in seen:
                seen.add(y)
                q.append(y)
    return False


def main() -> None:
    n = len(HYPEREDGES)
    same = 0
    cross = 0
    total = 1 << n
    for mask in range(total):
        keep_bottom = tuple(bool((mask >> i) & 1) for i in range(n))
        if connected(keep_bottom, "u1", "u10"):
            same += 1
        if connected(keep_bottom, "u1", "u10'"):
            cross += 1

    result = {
        "problem_id": "MATH-10500",
        "model": "Hollom alternative bunkbed hypergraph percolation",
        "hyperedges": [list(e) for e in HYPEREDGES],
        "transversal": sorted(T),
        "total_configs": total,
        "count_u1_to_u10": same,
        "count_u1_to_u10_prime": cross,
        "P_same": f"{same}/{total}",
        "P_cross": f"{cross}/{total}",
        "checks": {
            "P_same_equals_12_over_64": same == 12,
            "P_cross_equals_13_over_64": cross == 13,
            "cross_strictly_greater": cross > same,
        },
        "settles": (
            "Hollom's hypergraph BBC counterexample (exact). "
            "Gladkov–Pak–Zimin arXiv:2410.02545 replace each 3-edge by a planar gadget "
            "to obtain a 7222-vertex graph counterexample to the original bunkbed conjecture."
        ),
        "verified": same == 12 and cross == 13 and cross > same,
    }
    out = Path(__file__).with_name("result.json")
    out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
    if not result["verified"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

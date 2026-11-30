#!/usr/bin/env python3
"""Independent exact verification script for ARXM-30089 spec audit.

Verifies Theorem 1.1 of Wu, Dong, Lai & Zeng (arXiv:2402.15669v1), which already
solves Brualdi & Goldwasser (1984) Problem 1 (minimum Laplacian ratio of n-vertex
trees with diameter >= k), and cross-checks direct Laplacian matrix permanent
against the Brualdi-Goldwasser matching expansion over all non-isomorphic trees
up to n = 9.
"""
from __future__ import annotations

import fractions
import json
import math
from collections import deque


def canonical_tree(n: int, edges: list[tuple[int, int]]) -> tuple:
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    # Find center(s)
    deg = [len(adj[i]) for i in range(n)]
    rem = set(range(n))
    leaves = [i for i in range(n) if deg[i] <= 1]
    while len(rem) > 2:
        nxt = []
        for u in leaves:
            rem.remove(u)
            for v in adj[u]:
                if v in rem:
                    deg[v] -= 1
                    if deg[v] == 1:
                        nxt.append(v)
        leaves = nxt

    def encode(u: int, p: int) -> tuple:
        kids = sorted(encode(v, u) for v in adj[u] if v != p)
        return tuple(kids)

    return min(encode(c, -1) for c in rem)


def all_nonisomorphic_trees(n: int) -> list[list[tuple[int, int]]]:
    if n == 1:
        return [[]]
    if n == 2:
        return [[(0, 1)]]
    prev = all_nonisomorphic_trees(n - 1)
    seen = set()
    out = []
    for edges in prev:
        for attach in range(n - 1):
            e2 = edges + [(attach, n - 1)]
            key = canonical_tree(n, e2)
            if key not in seen:
                seen.add(key)
                out.append(e2)
    return out


def tree_diameter(n: int, edges: list[tuple[int, int]]) -> int:
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    def bfs(start: int) -> tuple[int, int]:
        dist = [-1] * n
        dist[start] = 0
        q = deque([start])
        far = start
        while q:
            u = q.popleft()
            far = u
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        return far, dist[far]

    u, _ = bfs(0)
    _, d = bfs(u)
    return d


def permanent_ryser(M: list[list[int]]) -> int:
    n = len(M)
    total = 0
    for mask in range(1, 1 << n):
        bits = mask.bit_count()
        prod = 1
        for i in range(n):
            s = 0
            row = M[i]
            m = mask
            while m:
                lsb = m & -m
                j = lsb.bit_length() - 1
                s += row[j]
                m ^= lsb
            prod *= s
        if (n - bits) & 1:
            total -= prod
        else:
            total += prod
    return total


def laplacian_ratio_matching(n: int, edges: list[tuple[int, int]]) -> fractions.Fraction:
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    total = fractions.Fraction(0)

    def rec(idx: int, used: int, prod_deg: int) -> None:
        nonlocal total
        if idx == len(edges):
            total += fractions.Fraction(1, prod_deg)
            return
        rec(idx + 1, used, prod_deg)
        u, v = edges[idx]
        if not (used & (1 << u)) and not (used & (1 << v)):
            rec(idx + 1, used | (1 << u) | (1 << v), prod_deg * deg[u] * deg[v])

    rec(0, 0, 1)
    return total


def laplacian_ratio_direct(n: int, edges: list[tuple[int, int]]) -> fractions.Fraction:
    L = [[0] * n for _ in range(n)]
    deg = [0] * n
    for u, v in edges:
        L[u][v] = -1
        L[v][u] = -1
        deg[u] += 1
        deg[v] += 1
    pd = 1
    for i in range(n):
        L[i][i] = deg[i]
        pd *= deg[i]
    return fractions.Fraction(permanent_ryser(L), pd)


def broom_edges(n: int, k: int) -> list[tuple[int, int]]:
    # Path P_k on vertices 0..k-1 plus n-k pendant edges attached to vertex k-1 -> diameter k
    return [(i, i + 1) for i in range(k - 1)] + [(k - 1, j) for j in range(k, n)]


def broom_closed_form(n: int, k: int) -> float:
    s2 = math.sqrt(2.0)
    t1 = (1.0 + s2 - s2 / (2.0 * (n - k + 1))) * ((1.0 + s2) / 2.0) ** (k - 2)
    t2 = (1.0 - s2 + s2 / (2.0 * (n - k + 1))) * ((1.0 - s2) / 2.0) ** (k - 2)
    return t1 + t2


def main() -> None:
    report = {"verified_cases": [], "all_unique_broom_minimizer": True, "max_formula_abs_err": 0.0}
    for n in range(4, 10):
        trees = all_nonisomorphic_trees(n)
        records = []
        for edges in trees:
            d = tree_diameter(n, edges)
            pi_m = laplacian_ratio_matching(n, edges)
            if n <= 8:
                pi_d = laplacian_ratio_direct(n, edges)
                assert pi_m == pi_d, f"Mismatch at n={n}: {pi_m} != {pi_d}"
            records.append((canonical_tree(n, edges), d, pi_m))
        for k in range(2, n):
            cand = [r for r in records if r[1] >= k]
            min_pi = min(r[2] for r in cand)
            mins = [r for r in cand if r[2] == min_pi]
            broom_key = canonical_tree(n, broom_edges(n, k))
            is_unique_broom = len(mins) == 1 and mins[0][0] == broom_key
            form_val = broom_closed_form(n, k)
            err = abs(float(min_pi) - form_val)
            report["max_formula_abs_err"] = max(report["max_formula_abs_err"], err)
            if not is_unique_broom or err > 1e-12:
                report["all_unique_broom_minimizer"] = False
            report["verified_cases"].append({
                "n": n,
                "k": k,
                "trees_checked": len(cand),
                "min_pi_exact": f"{min_pi.numerator}/{min_pi.denominator}",
                "formula_err": round(err, 16),
                "unique_minimizer_is_broom": is_unique_broom,
            })
    assert report["all_unique_broom_minimizer"]
    print(json.dumps({
        "status": "VERIFIED_THEOREM_1_1_ALREADY_SOLVED",
        "total_n_k_pairs_verified": len(report["verified_cases"]),
        "max_n_exhaustive": 9,
        "direct_ryser_cross_check_max_n": 8,
        "all_unique_broom_minimizer": report["all_unique_broom_minimizer"],
        "max_formula_abs_err": report["max_formula_abs_err"],
        "sample_cases": report["verified_cases"][-6:],
    }, indent=2))


if __name__ == "__main__":
    main()

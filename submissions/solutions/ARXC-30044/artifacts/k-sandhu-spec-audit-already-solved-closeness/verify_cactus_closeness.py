#!/usr/bin/env python3
"""Independent exact-rational audit of ARXC-30044 / Hayat & Xu (arXiv:2311.18671v1).

1. Exhaustively enumerates all non-isomorphic cacti in D(n, k) (n vertices, k cycles,
   0 <= k <= floor((n-1)/2)) for 3 <= n <= 9 (885 graphs across 23 classes) and
   computes exact Dangalchev closeness C(G) = sum_{u != v} 2^{-d_G(u,v)} in Q.
2. Confirms the reversed-inequality typo in Theorem 1.1 of arXiv:2311.18671v1
   (which prints C(G) <= C(D*) instead of C(G) >= C(D*)).
3. Demonstrates exact counterexamples to the UNIQUENESS claim in both Poklukar &
   Zerovnik's Problem 1 and Hayat & Xu's Theorem 1.1:
   - (n=4, k=1): C_4 and D(4; 0, 1) (paw graph) are non-isomorphic cacti in D(4, 1)
     both achieving the exact minimum closeness C = 5.
   - (n >= 9, k=3): Every 3-triangle chain obtained from P_{n-3} by turning the
     first edge, last edge, and any interior edge into triangles has the exact same
     closeness C = 2n as D(n; 1, 2), because any path of length >= 0 ending in a
     single triangle has root closeness identically equal to 1 (refuting the strict
     inequality step in Lemma 2.7 / L6 of arXiv:2311.18671v1).
"""

from collections import deque
from fractions import Fraction
import sys


def is_cactus_with_k_cycles(n: int, edges: list[tuple[int, int]], k: int) -> bool:
    if len(edges) != n - 1 + k:
        return False
    adj = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))

    disc = [-1] * n
    low = [0] * n
    timer = 0
    edge_stack: list[int] = []
    blocks: list[list[int]] = []

    def dfs(u: int, parent_edge: int) -> None:
        nonlocal timer
        disc[u] = low[u] = timer
        timer += 1
        for v, eidx in adj[u]:
            if eidx == parent_edge:
                continue
            if disc[v] == -1:
                edge_stack.append(eidx)
                dfs(v, eidx)
                low[u] = min(low[u], low[v])
                if low[v] >= disc[u]:
                    block = []
                    while True:
                        e = edge_stack.pop()
                        block.append(e)
                        if e == eidx:
                            break
                    blocks.append(block)
            elif disc[v] < disc[u]:
                edge_stack.append(eidx)
                low[u] = min(low[u], disc[v])

    dfs(0, -1)
    if any(d == -1 for d in disc):
        return False

    cycle_blocks = 0
    for block in blocks:
        if len(block) == 1:
            continue
        deg: dict[int, int] = {}
        for eidx in block:
            u, v = edges[eidx]
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        if all(d == 2 for d in deg.values()):
            cycle_blocks += 1
        else:
            return False
    return cycle_blocks == k


def vertex_closeness(n: int, edges: list[tuple[int, int]], s: int) -> Fraction:
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dist = [-1] * n
    dist[s] = 0
    q = deque([s])
    total = Fraction(0)
    while q:
        u = q.popleft()
        du = dist[u]
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = du + 1
                total += Fraction(1, 1 << (du + 1))
                q.append(v)
    return total


def closeness(n: int, edges: list[tuple[int, int]]) -> Fraction:
    return sum((vertex_closeness(n, edges, s) for s in range(n)), Fraction(0))


def build_D(n: int, k1: int, k2: int) -> list[tuple[int, int]]:
    k = k1 + k2
    p = n - k
    assert p >= 1 and k1 + k2 <= p - 1
    edges = [(i, i + 1) for i in range(p - 1)]
    nxt = p
    for i in range(k1):
        edges.append((nxt, i))
        edges.append((nxt, i + 1))
        nxt += 1
    for j in range(k2):
        u = p - 1 - k2 + j
        edges.append((nxt, u))
        edges.append((nxt, u + 1))
        nxt += 1
    assert nxt == n
    return edges


def build_three_tri_chain(a: int, b: int) -> tuple[int, list[tuple[int, int]]]:
    """Path P_{a+b+4} with triangles on first edge, edge (1+a, 2+a), and last edge."""
    p = a + b + 4
    edges = [(i, i + 1) for i in range(p - 1)]
    nxt = p
    for u in [0, 1 + a, 2 + a + b]:
        edges.append((nxt, u))
        edges.append((nxt, u + 1))
        nxt += 1
    return nxt, edges


def wl_signature(n: int, edges: list[tuple[int, int]]) -> tuple:
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    colors = [len(adj[i]) for i in range(n)]
    for _ in range(n):
        new_colors = [
            (colors[i], tuple(sorted(colors[j] for j in adj[i])))
            for i in range(n)
        ]
        palette = {c: idx for idx, c in enumerate(sorted(set(new_colors)))}
        colors = [palette[c] for c in new_colors]
    return tuple(sorted(colors))


def are_isomorphic(n: int, e1: list[tuple[int, int]], e2: list[tuple[int, int]]) -> bool:
    if len(e1) != len(e2):
        return False
    a1 = [set() for _ in range(n)]
    a2 = [set() for _ in range(n)]
    for u, v in e1:
        a1[u].add(v)
        a1[v].add(u)
    for u, v in e2:
        a2[u].add(v)
        a2[v].add(u)
    if sorted(len(s) for s in a1) != sorted(len(s) for s in a2):
        return False
    order = sorted(range(n), key=lambda u: -len(a1[u]))
    by_deg: dict[int, list[int]] = {}
    for v in range(n):
        by_deg.setdefault(len(a2[v]), []).append(v)
    mapping = [-1] * n
    used = [False] * n

    def bt(idx: int) -> bool:
        if idx == n:
            return True
        u = order[idx]
        for v in by_deg[len(a1[u])]:
            if used[v]:
                continue
            if all(mapping[w] == -1 or mapping[w] in a2[v] for w in a1[u]):
                mapping[u] = v
                used[v] = True
                if bt(idx + 1):
                    return True
                mapping[u] = -1
                used[v] = False
        return False

    return bt(0)


def enumerate_cacti(n: int, k: int) -> list[list[tuple[int, int]]]:
    memo: dict[tuple[int, int], list[list[tuple[int, int]]]] = {}

    def gen(cur_n: int, cur_k: int) -> list[list[tuple[int, int]]]:
        if (cur_n, cur_k) in memo:
            return memo[(cur_n, cur_k)]
        if cur_n == 1 and cur_k == 0:
            memo[(1, 0)] = [[]]
            return [[]]
        if cur_k < 0 or cur_n < 1 + 2 * cur_k:
            memo[(cur_n, cur_k)] = []
            return []

        buckets: dict[tuple, list[list[tuple[int, int]]]] = {}

        def add_graph(edges: list[tuple[int, int]]) -> None:
            sig = (closeness(cur_n, edges), wl_signature(cur_n, edges))
            bucket = buckets.setdefault(sig, [])
            for existing in bucket:
                if are_isomorphic(cur_n, edges, existing):
                    return
            bucket.append(edges)

        if cur_n - 1 >= 1 + 2 * cur_k:
            for base in gen(cur_n - 1, cur_k):
                for u in range(cur_n - 1):
                    add_graph(base + [(u, cur_n - 1)])

        if cur_k >= 1:
            for r in range(3, cur_n - 2 * (cur_k - 1) + 1):
                prev_n = cur_n - (r - 1)
                for base in gen(prev_n, cur_k - 1):
                    for u in range(prev_n):
                        new_edges = list(base)
                        cyc = [u] + list(range(prev_n, cur_n))
                        for i in range(r):
                            new_edges.append((cyc[i], cyc[(i + 1) % r]))
                        add_graph(new_edges)

        res = [g for bucket in buckets.values() for g in bucket]
        memo[(cur_n, cur_k)] = res
        return res

    return gen(n, k)


def main() -> int:
    print("=== Part 1: Exhaustive audit of D(n, k) for 3 <= n <= 9 ===")
    print(f"{'(n, k)':<10} {'|D(n,k)|':>8} {'min C(G)':>12} {'C(D*)':>12} {'#minimizers':>12}")
    print("-" * 60)

    total_graphs = 0
    non_unique_cases = []
    for n in range(3, 10):
        for k in range(0, (n - 1) // 2 + 1):
            cacti = enumerate_cacti(n, k)
            for g in cacti:
                assert is_cactus_with_k_cycles(n, g, k)
            d_star = build_D(n, k // 2, (k + 1) // 2)
            assert is_cactus_with_k_cycles(n, d_star, k)
            c_star = closeness(n, d_star)
            vals = [(closeness(n, g), g) for g in cacti]
            min_c = min(v for v, _ in vals)
            assert min_c == c_star, f"D* is not a minimizer for ({n},{k})!"
            mins = [g for v, g in vals if v == min_c]
            total_graphs += len(cacti)
            if len(mins) > 1:
                non_unique_cases.append((n, k, min_c, len(mins)))
            print(f"({n}, {k}){'':<4} {len(cacti):>8} {str(min_c):>12} {str(c_star):>12} {len(mins):>12}")

    print(f"\nChecked {total_graphs} non-isomorphic cacti across 23 classes D(n, k).")
    print(f"Non-unique minimizer classes found for n <= 9: {non_unique_cases}")
    assert non_unique_cases == [(4, 1, Fraction(5), 2), (9, 3, Fraction(18), 2)]

    print("\n=== Part 2: Reversed-inequality typo in arXiv:2311.18671v1 Theorem 1.1 ===")
    d51 = build_D(5, 0, 1)
    star_tri = [(0, 1), (1, 2), (2, 0), (0, 3), (0, 4)]
    assert is_cactus_with_k_cycles(5, star_tri, 1)
    c_d51 = closeness(5, d51)
    c_star_tri = closeness(5, star_tri)
    assert c_d51 == Fraction(7) and c_star_tri == Fraction(15, 2) and c_d51 < c_star_tri
    print(f"D(5;0,1) closeness = {c_d51} < star-triangle closeness = {c_star_tri}.")
    print("Thus Theorem 1.1's printed 'C(G) <= C(D*)' has a reversed inequality sign.")

    print("\n=== Part 3: Counterexample 1 — (n=4, k=1) non-uniqueness ===")
    c4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
    paw = build_D(4, 0, 1)
    assert is_cactus_with_k_cycles(4, c4, 1) and is_cactus_with_k_cycles(4, paw, 1)
    assert not are_isomorphic(4, c4, paw)
    assert closeness(4, c4) == closeness(4, paw) == Fraction(5)
    print("C_4 and D(4;0,1) (paw) are non-isomorphic in D(4,1) and both have C(G) = 5.")

    print("\n=== Part 4: Counterexample 2 — Infinite family for k=3, n >= 9 (Lemma 2.7 failure) ===")
    # Show root closeness of K_3 plus a path of length ell >= 0 is identically 1
    for ell in range(0, 6):
        nv = 3 + ell
        edges = [(0, 1), (1, 2), (2, 0)] + [(2 + i, 3 + i) for i in range(ell)]
        root = 2 + ell
        rc = vertex_closeness(nv, edges, root)
        assert rc == Fraction(1), f"Expected root closeness 1, got {rc}"
    print("Verified: K_3 with pendant path of length ell in {0..5} has root closeness = 1 identically.")
    print("This refutes Hayat & Xu Lemma 2.7 (L6), which claims C_{H1}(v1) - C_{H2}(v2) < 0 when |V(H1)| < |V(H2)|.")

    for n in range(9, 15):
        d_star = build_D(n, 1, 2)
        c_star = closeness(n, d_star)
        n2, chain = build_three_tri_chain(1, n - 8)
        assert n2 == n and is_cactus_with_k_cycles(n, chain, 3)
        c_chain = closeness(n, chain)
        assert not are_isomorphic(n, d_star, chain)
        assert c_star == c_chain == Fraction(2 * n)
        print(f"  n={n}, k=3: C(D({n};1,2)) = C(3-tri chain(1,{n-8})) = {c_star} (non-isomorphic)")

    print("\nPASS: All ARXC-30044 audit checks verified with exact rational arithmetic.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

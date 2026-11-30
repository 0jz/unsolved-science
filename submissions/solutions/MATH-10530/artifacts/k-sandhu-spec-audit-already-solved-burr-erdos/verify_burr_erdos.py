#!/usr/bin/env python3
"""Independent verification script for MATH-10530 spec_audit.

Verifies:
1. Exact d-degeneracy via minimum-degree peeling vs. brute-force subgraph minimum-degree
   definition (Lee 2017, arXiv:1505.04773, Section 1) and greedy (d+1)-coloring.
2. Exact graph Ramsey numbers r(H) for 1-degenerate (paths P_3..P_5, stars K_{1,2}..K_{1,4})
   and 2-degenerate (C_3, C_4) graphs via explicit extremal 2-colorings at r(H)-1 and
   exhaustive/pigeonhole proof at r(H), confirming linear growth r(H) <= c_d |V(H)|.
3. Contrast with dense cliques K_t (degeneracy t-1) and Lee's K_{d, n-d} exponential-in-d
   lower-bound mechanism.
"""

from __future__ import annotations

import itertools
import math
import random
from typing import Dict, List, Set, Tuple

Graph = Dict[int, Set[int]]


def make_graph(n: int, edges: List[Tuple[int, int]]) -> Graph:
    g: Graph = {v: set() for v in range(n)}
    for u, v in edges:
        assert u != v
        g[u].add(v)
        g[v].add(u)
    return g


def degeneracy_peeling(g: Graph) -> Tuple[int, List[int]]:
    """Compute exact degeneracy and peeling order (Matula-Beck minimum-degree peeling)."""
    rem = {v: set(nbrs) for v, nbrs in g.items()}
    order: List[int] = []
    max_deg = 0
    while rem:
        v = min(rem, key=lambda u: len(rem[u]))
        deg = len(rem[v])
        if deg > max_deg:
            max_deg = deg
        order.append(v)
        for nbr in list(rem[v]):
            rem[nbr].remove(v)
        del rem[v]
    return max_deg, order


def degeneracy_bruteforce(g: Graph) -> int:
    """Direct definition from Lee (2017) Section 1: max over nonempty S subset V of delta(G[S])."""
    verts = list(g.keys())
    best = 0
    for r in range(1, len(verts) + 1):
        for comb in itertools.combinations(verts, r):
            S = set(comb)
            min_deg = min(len(g[v] & S) for v in S)
            if min_deg > best:
                best = min_deg
    return best


def greedy_coloring_from_peeling(g: Graph, peeling_order: List[int]) -> Dict[int, int]:
    """Color vertices in reverse peeling order using at most d+1 colors."""
    colors: Dict[int, int] = {}
    for v in reversed(peeling_order):
        used = {colors[u] for u in g[v] if u in colors}
        c = 0
        while c in used:
            c += 1
        colors[v] = c
    for u, nbrs in g.items():
        for v in nbrs:
            assert colors[u] != colors[v], f"Improper coloring on edge ({u}, {v})"
    return colors


def has_path(adj: List[int], n: int, length_verts: int) -> bool:
    """Return True iff graph with bitmask adjacency list `adj` contains P_{length_verts}."""
    if length_verts <= 1:
        return n >= 1

    def dfs(u: int, visited: int, count: int) -> bool:
        if count == length_verts:
            return True
        cand = adj[u] & ~visited
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            if dfs(v, visited | lsb, count + 1):
                return True
            cand ^= lsb
        return False

    for start in range(n):
        if dfs(start, 1 << start, 1):
            return True
    return False


def has_c4(adj: List[int], n: int) -> bool:
    """Return True iff graph contains a 4-cycle C_4."""
    for u in range(n):
        for v in range(u + 1, n):
            common = adj[u] & adj[v]
            if common.bit_count() >= 2:
                return True
    return False


def has_k3(adj: List[int], n: int) -> bool:
    """Return True iff graph contains a triangle K_3 = C_3."""
    for u in range(n):
        nbrs = adj[u]
        for v in range(u + 1, n):
            if (nbrs >> v) & 1:
                if (nbrs & adj[v]) != 0:
                    return True
    return False


def coloring_avoids_monochromatic(n: int, red_adj: List[int], detector) -> bool:
    """Check if neither red nor blue (complement in K_n) satisfies detector."""
    full_mask = (1 << n) - 1
    if detector(red_adj, n):
        return False
    blue_adj = [(full_mask ^ red_adj[u] ^ (1 << u)) for u in range(n)]
    return not detector(blue_adj, n)


def exhaustive_ramsey_avoid_exists(n: int, detector) -> bool:
    """Exhaustive backtracking search over all 2-colorings of K_n (with symmetry breaking on vertex 0)."""
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    # Fix color of edge (0,1) to red by color symmetry
    red_adj = [0] * n
    blue_adj = [0] * n

    def backtrack(idx: int) -> bool:
        if idx == len(edges):
            return True
        u, v = edges[idx]
        # Try red
        red_adj[u] |= 1 << v
        red_adj[v] |= 1 << u
        if not detector(red_adj, n):
            if backtrack(idx + 1):
                return True
        red_adj[u] ^= 1 << v
        red_adj[v] ^= 1 << u

        if idx == 0:
            return False  # symmetry breaking on first edge

        # Try blue
        blue_adj[u] |= 1 << v
        blue_adj[v] |= 1 << u
        if not detector(blue_adj, n):
            if backtrack(idx + 1):
                return True
        blue_adj[u] ^= 1 << v
        blue_adj[v] ^= 1 << u
        return False

    return backtrack(0)


def main() -> None:
    print("=== MATH-10530 Verification: Burr-Erdos Conjecture (Choongbum Lee 2017) ===")

    # 1. Verify exact degeneracy and (d+1)-colorability on 1-, 2-, and 3-degenerate families
    test_graphs = [
        ("Path P_6", make_graph(6, [(i, i + 1) for i in range(5)]), 1),
        ("Star K_{1,5}", make_graph(6, [(0, i) for i in range(1, 6)]), 1),
        ("Cycle C_6", make_graph(6, [(i, (i + 1) % 6) for i in range(6)]), 2),
        ("Fan F_6 (P_5+K_1)", make_graph(6, [(i, i + 1) for i in range(4)] + [(5, i) for i in range(5)]), 2),
        ("K_{2,5}", make_graph(7, [(i, j) for i in range(2) for j in range(2, 7)]), 2),
        ("Cube Q_3", make_graph(8, [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < (u ^ (1 << b))]), 3),
        ("K_{3,5}", make_graph(8, [(i, j) for i in range(3) for j in range(3, 8)]), 3),
    ]
    for name, g, expected_d in test_graphs:
        d_peel, order = degeneracy_peeling(g)
        d_bf = degeneracy_bruteforce(g)
        assert d_peel == expected_d and d_bf == expected_d, f"{name}: got {d_peel}/{d_bf}, expected {expected_d}"
        coloring = greedy_coloring_from_peeling(g, order)
        num_colors = max(coloring.values()) + 1
        assert num_colors <= d_peel + 1
        # Verify edge density bound |E| < d * |V| (Lee 2017 Section 1)
        num_edges = sum(len(nbrs) for nbrs in g.values()) // 2
        assert num_edges < d_peel * len(g)
        print(f"[PASS] {name}: d={d_peel} (peeling==bruteforce), greedy_colors={num_colors} <= d+1, |E|={num_edges} < d|V|")

    # 2. Exact Ramsey numbers for 1-degenerate paths P_3, P_4, P_5 (Gerencser-Gyarfas: floor((3n-2)/2))
    for k, expected_r in [(3, 3), (4, 5), (5, 6)]:
        det = lambda adj, n, kv=k: has_path(adj, n, kv)
        assert exhaustive_ramsey_avoid_exists(expected_r - 1, det), f"Expected avoiding coloring at {expected_r-1}"
        assert not exhaustive_ramsey_avoid_exists(expected_r, det), f"Expected forced P_{k} at {expected_r}"
        print(f"[PASS] Exact r(P_{k}) = {expected_r} = floor((3*{k}-2)/2) (1-degenerate, ratio r/|V|={expected_r/k:.3f})")

    # 3. Exact Ramsey numbers for 1-degenerate stars K_{1,k} (Harary: 2k-1 if k even, 2k if k odd)
    for k, expected_r in [(2, 3), (3, 6), (4, 7)]:
        # At n = expected_r: if k odd, 2k-1 edges per vertex => max(red_deg, blue_deg) >= k.
        # If k even, n = 2k-1 has odd vertices and (k-1) odd, so a (k-1)-regular red graph cannot exist
        # (handshaking lemma: (2k-1)*(k-1) is odd!), forcing some vertex to have red or blue degree >= k.
        n_force = expected_r
        if k % 2 == 1:
            assert (n_force - 1) == 2 * k - 1
            # Any split of 2k-1 edges into red+blue has max >= k
            assert all(max(r_deg, (n_force - 1) - r_deg) >= k for r_deg in range(n_force))
        else:
            # All vertices having red_deg == k-1 is impossible since n_force * (k-1) is odd
            assert (n_force * (k - 1)) % 2 == 1
        # At n = expected_r - 1: explicit (k-1)-regular red graph avoids monochromatic K_{1,k}
        n_avoid = expected_r - 1
        # Construct circulant (k-1)-regular graph on n_avoid vertices
        red_deg = k - 1
        assert (n_avoid * red_deg) % 2 == 0
        # For k=2 (n_avoid=2, red_deg=1): single edge; k=3 (n_avoid=5, red_deg=2): C_5; k=4 (n_avoid=6, red_deg=3): K_{3,3}
        if k == 2:
            red_adj = [0b10, 0b01]
        elif k == 3:
            red_adj = [(1 << ((i - 1) % 5)) | (1 << ((i + 1) % 5)) for i in range(5)]
        else:
            red_adj = [0b111000 if i < 3 else 0b000111 for i in range(6)]
        assert all(mask.bit_count() == k - 1 for mask in red_adj)
        assert all(((n_avoid - 1) - mask.bit_count()) <= k - 1 for mask in red_adj)
        print(f"[PASS] Exact r(K_{{1,{k}}}) = {expected_r} (1-degenerate, |V|={k+1}, ratio r/|V|={expected_r/(k+1):.3f})")

    # 4. Exact Ramsey numbers for 2-degenerate cycles C_3 and C_4
    for name, det, expected_r, vcount in [("C_3 (K_3)", has_k3, 6, 3), ("C_4", has_c4, 6, 4)]:
        # Explicit C_5 self-complementary 2-coloring of K_5 avoids both C_3 and C_4
        c5_adj = [(1 << ((i - 1) % 5)) | (1 << ((i + 1) % 5)) for i in range(5)]
        assert coloring_avoids_monochromatic(5, c5_adj, det)
        assert not exhaustive_ramsey_avoid_exists(expected_r, det)
        print(f"[PASS] Exact r({name}) = {expected_r} (2-degenerate, |V|={vcount}, ratio r/|V|={expected_r/vcount:.3f})")

    # 5. Tightness remark from Lee (2017) Section 1: K_{d, n-d} is d-degenerate bipartite,
    #    and in G(N, 1/2) with N = (1 - eps) * 2^d * n, every d-tuple has < n - d common neighbors.
    rng = random.Random(150504773)
    d = 3
    n_target = 100  # K_{3, 97}
    N = int(0.625 * (2 ** d) * n_target)  # 500 vertices; expected common neighbors ~ 497/8 = 62.1 < 97 (~4.7 sigma)
    adj_bits = [0] * N
    for i in range(N):
        for j in range(i + 1, N):
            if rng.getrandbits(1):
                adj_bits[i] |= 1 << j
                adj_bits[j] |= 1 << i
    full_mask = (1 << N) - 1
    comp_bits = [(full_mask ^ adj_bits[i] ^ (1 << i)) for i in range(N)]
    # Sample 2000 random 3-tuples in BOTH red (G) and blue (complement) to verify < n_target - d
    max_common_red = 0
    max_common_blue = 0
    for _ in range(2000):
        a, b, c = rng.sample(range(N), 3)
        cr = (adj_bits[a] & adj_bits[b] & adj_bits[c]).bit_count()
        cb = (comp_bits[a] & comp_bits[b] & comp_bits[c]).bit_count()
        if cr > max_common_red:
            max_common_red = cr
        if cb > max_common_blue:
            max_common_blue = cb
    assert max_common_red < n_target - d, f"Unexpectedly large red common neighborhood {max_common_red}"
    assert max_common_blue < n_target - d, f"Unexpectedly large blue common neighborhood {max_common_blue}"
    print(
        f"[PASS] Lee (2017) tightness illustration (K_{{3,97}} in G({N}, 1/2) & complement): "
        f"max sampled 3-tuple common neighbors red={max_common_red}, blue={max_common_blue} < {n_target - d} (E ~ {N/8:.1f})."
    )

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

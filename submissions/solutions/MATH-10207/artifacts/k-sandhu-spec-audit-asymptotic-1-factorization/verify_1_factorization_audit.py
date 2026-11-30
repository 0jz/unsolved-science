#!/usr/bin/env python3
"""Independent verification script for MATH-10207 spec_audit.

Verifies sharpness, multigraph loophole, and explicit 1-factorizations for the
1-Factorization Conjecture (Chetwynd & Hilton 1985; proved for all sufficiently
large n by Csaba, Kuhn, Lo, Osthus, and Treglown, Memoirs of the AMS 244(1154),
2016, arXiv:1401.4159, DOI 10.1090/memo/1154, Theorem 1.1 / \\label{1factthm}):
1. Missing 'simple' hypothesis loophole: for n = 3 (odd), k = 4 >= n, the
   loopless 4-regular multigraph 2 * (doubled K_3) on 2n = 6 vertices has two
   odd components of size 3 and therefore ZERO 1-factors (not 1-factorable!).
2. Sharpness of the Chetwynd-Hilton threshold k >= 2*ceil(n/2) - 1:
   - Odd n in {3, 5, 7}: G = K_n + K_n on 2n vertices is simple, (n-1)-regular
     (just 1 below the threshold k = n), yet has odd components of size n and
     therefore ZERO 1-factors!
   - Even n = 4: simple (n-2)-regular = 2-regular graph C_3 + C_5 on 2n = 8
     vertices (just 1 below the threshold k = n - 1 = 3) has odd components
     and ZERO 1-factors!
3. Explicit 1-factorizations at the exact threshold for small even orders 2n:
   - 2n = 6 (n=3 odd, k=3): K_{3,3} (3-regular) decomposed into 3 disjoint 1-factors.
   - 2n = 8 (n=4 even, k=3): Q_3 (3-cube, 3-regular) decomposed into 3 disjoint 1-factors.
   - 2n = 10 (n=5 odd, k=5): K_{5,5} (5-regular) decomposed into 5 disjoint 1-factors.
"""

from __future__ import annotations

from typing import Dict, List, Set, Tuple

Edge = Tuple[int, int]


def verify_1_factorization(n_verts: int, edges: Set[Edge], factors: List[List[Edge]], k: int) -> None:
    assert len(factors) == k, f"Expected {k} 1-factors, got {len(factors)}"
    covered: Set[Edge] = set()
    for f in factors:
        assert len(f) == n_verts // 2, f"1-factor must have {n_verts // 2} edges"
        verts_seen: Set[int] = set()
        for u, v in f:
            e = (min(u, v), max(u, v))
            assert e in edges, f"Edge {e} not in graph"
            assert e not in covered, f"Edge {e} used in multiple 1-factors"
            assert u not in verts_seen and v not in verts_seen, f"Vertex repeated in 1-factor {f}"
            verts_seen.add(u)
            verts_seen.add(v)
            covered.add(e)
        assert len(verts_seen) == n_verts
    assert covered == edges, "1-factors do not partition all edges of G"


def connected_component_sizes(n_verts: int, edges: List[Edge]) -> List[int]:
    adj: Dict[int, Set[int]] = {v: set() for v in range(n_verts)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    seen: Set[int] = set()
    sizes: List[int] = []
    for v in range(n_verts):
        if v in seen:
            continue
        comp = {v}
        stack = [v]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if w not in comp:
                    comp.add(w)
                    stack.append(w)
        seen |= comp
        sizes.append(len(comp))
    return sorted(sizes)


def main() -> None:
    print("=== MATH-10207 Verification: 1-Factorization Conjecture (Csaba-Kuhn-Lo-Osthus-Treglown 2016) ===")

    # 1. Multigraph loophole (missing 'simple' hypothesis): n=3 (odd), 2n=6, k=4 >= n
    #    Two disjoint doubled triangles: loopless, 4-regular, yet both components have odd size 3!
    multi_edges = [
        (0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0),
        (3, 4), (3, 4), (4, 5), (4, 5), (5, 3), (5, 3),
    ]
    deg = [0] * 6
    for u, v in multi_edges:
        deg[u] += 1
        deg[v] += 1
    assert deg == [4] * 6
    comps = connected_component_sizes(6, multi_edges)
    assert comps == [3, 3] and all(c % 2 == 1 for c in comps)
    print("[PASS] Multigraph loophole verified: loopless 4-regular multigraph on 2n=6 (k=4>=n) has odd components [3,3] => 0 1-factors.")

    # 2. Sharpness of Chetwynd-Hilton threshold k >= n (odd n) and k >= n-1 (even n):
    for n in (3, 5, 7):
        # Simple (n-1)-regular graph K_n + K_n on 2n vertices
        e_kn = [(i, j) for i in range(n) for j in range(i + 1, n)] + [
            (n + i, n + j) for i in range(n) for j in range(i + 1, n)
        ]
        assert connected_component_sizes(2 * n, e_kn) == [n, n]
        assert n % 2 == 1  # odd components => zero 1-factors
    # Even n = 4: simple 2-regular graph C_3 + C_5 on 2n = 8 vertices (k = n - 2 = 2)
    e_c3c5 = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 6), (6, 7), (7, 3)]
    assert connected_component_sizes(8, e_c3c5) == [3, 5]
    print("[PASS] Threshold sharpness verified: K_n+K_n (odd n=3,5,7, k=n-1) and C_3+C_5 (even n=4, k=n-2) have odd components => 0 1-factors.")

    # 3. Explicit 1-factorizations at the exact Chetwynd-Hilton threshold:
    # 3a. 2n = 6 (n=3 odd, k=3): K_{3,3}
    e_k33 = {(i, 3 + j) for i in range(3) for j in range(3)}
    f_k33 = [[(i, 3 + (i + s) % 3) for i in range(3)] for s in range(3)]
    verify_1_factorization(6, e_k33, f_k33, k=3)

    # 3b. 2n = 8 (n=4 even, k=3): 3-cube Q_3
    e_q3 = {(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < (u ^ (1 << b))}
    f_q3 = [[(u, u ^ (1 << b)) for u in range(8) if not ((u >> b) & 1)] for b in range(3)]
    verify_1_factorization(8, e_q3, f_q3, k=3)

    # 3c. 2n = 10 (n=5 odd, k=5): K_{5,5}
    e_k55 = {(i, 5 + j) for i in range(5) for j in range(5)}
    f_k55 = [[(i, 5 + (i + s) % 5) for i in range(5)] for s in range(5)]
    verify_1_factorization(10, e_k55, f_k55, k=5)

    print("[PASS] Explicit threshold 1-factorizations verified for K_{3,3} (2n=6,k=3), Q_3 (2n=8,k=3), and K_{5,5} (2n=10,k=5).")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

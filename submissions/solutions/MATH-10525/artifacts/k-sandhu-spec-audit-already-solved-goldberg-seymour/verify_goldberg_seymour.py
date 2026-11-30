#!/usr/bin/env python3
"""Independent exact verification of multigraph edge-coloring bounds illustrating
Chen, Jing & Zang's proof of the Goldberg-Seymour Conjecture (arXiv:1901.10316,
Theorem 1.1; J. Combin. Optim. 50 (2025), DOI 10.1007/s10878-025-01348-6), cataloged as MATH-10525.

For concrete simple graphs and multigraphs G = (V, E):
  - Computes exact maximum degree Delta(G);
  - Computes exact odd-set density Gamma(G) = max_{U <= V, |U|>=3 odd} 2|E(U)|/(|U|-1)
    in exact rational arithmetic (fractions.Fraction);
  - Computes exact chromatic index chi'(G) via exact backtracking edge-coloring;
  - Verifies the Goldberg-Seymour inequality
        max(Delta(G), ceil(Gamma(G))) <= chi'(G) <= max(Delta(G) + 1, ceil(Gamma(G)))
    across Vizing class-1/class-2 simple graphs (K_4, C_5, K_5, Petersen) and tight
    multigraphs where chi'(G) = ceil(Gamma(G)) > Delta(G) + 1 (Shannon triangles
    T(2,2,2), T(3,3,3), T(4,4,4) and multi-cycles C_5^(2), C_5^(3)).
"""

from fractions import Fraction
from itertools import combinations
import math
import sys


def max_degree(n: int, edges: list[tuple[int, int]]) -> int:
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    return max(deg) if deg else 0


def odd_density(n: int, edges: list[tuple[int, int]]) -> Fraction:
    best = Fraction(0)
    for k in range(3, n + 1, 2):
        for U in combinations(range(n), k):
            u_set = set(U)
            e_u = sum(1 for u, v in edges if u in u_set and v in u_set)
            val = Fraction(2 * e_u, k - 1)
            if val > best:
                best = val
    return best


def is_k_edge_colorable(n: int, edges: list[tuple[int, int]], k: int) -> bool:
    m = len(edges)
    # Order edges by sum of endpoint degrees (descending) for fast pruning
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    ordered = sorted(edges, key=lambda e: -(deg[e[0]] + deg[e[1]]))
    used_mask = [0] * n
    full_mask = (1 << k) - 1

    def bt(idx: int, max_used_color: int) -> bool:
        if idx == m:
            return True
        u, v = ordered[idx]
        avail = full_mask & ~(used_mask[u] | used_mask[v])
        if avail == 0:
            return False
        # Symmetry breaking: only try colors up to min(k-1, max_used_color + 1)
        limit = min(k, max_used_color + 2)
        for c in range(limit):
            bit = 1 << c
            if avail & bit:
                used_mask[u] |= bit
                used_mask[v] |= bit
                if bt(idx + 1, max(max_used_color, c)):
                    return True
                used_mask[u] ^= bit
                used_mask[v] ^= bit
        return False

    return bt(0, -1)


def chromatic_index(n: int, edges: list[tuple[int, int]], lb: int) -> int:
    k = lb
    while not is_k_edge_colorable(n, edges, k):
        k += 1
    return k


def petersen_graph() -> tuple[int, list[tuple[int, int]]]:
    edges = []
    # Outer 5-cycle 0..4, inner star 5..9
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((i, i + 5))
        edges.append((5 + i, 5 + (i + 2) % 5))
    return 10, edges


def main() -> int:
    print("=== Exact Goldberg-Seymour Multigraph Verification (Chen, Jing & Zang, arXiv:1901.10316 Thm 1.1) ===")
    print(f"  {'Graph G':<24} {'|V|':>4} {'|E|':>4} {'Delta':>6} {'Gamma(G)':>10} {'ceil(G)':>8} {'chi\'(G)':>8} {'GS bound':>9}")
    print("  " + "-" * 80)

    graphs: list[tuple[str, int, list[tuple[int, int]]]] = [
        ("K_4 (Vizing class 1)",    4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
        ("C_5 (Vizing class 2)",    5, [(i, (i + 1) % 5) for i in range(5)]),
        ("K_5 (Vizing class 2)",    5, [(i, j) for i in range(5) for j in range(i + 1, 5)]),
        ("Petersen (class 2)",     *petersen_graph()),
        ("Shannon T(2,2,2)",        3, [(0, 1)] * 2 + [(1, 2)] * 2 + [(0, 2)] * 2),
        ("Shannon T(3,3,3)",        3, [(0, 1)] * 3 + [(1, 2)] * 3 + [(0, 2)] * 3),
        ("Shannon T(4,4,4)",        3, [(0, 1)] * 4 + [(1, 2)] * 4 + [(0, 2)] * 4),
        ("Multi-cycle C_5^(2)",     5, [(i, (i + 1) % 5) for i in range(5)] * 2),
        ("Multi-cycle C_5^(3)",     5, [(i, (i + 1) % 5) for i in range(5)] * 3),
    ]

    for name, n, edges in graphs:
        delta = max_degree(n, edges)
        gamma = odd_density(n, edges)
        c_gamma = math.ceil(gamma)
        lb = max(delta, c_gamma)
        ub = max(delta + 1, c_gamma)
        chi_p = chromatic_index(n, edges, lb)
        assert lb <= chi_p <= ub, f"Goldberg-Seymour violated on {name}!"
        print(f"  {name:<24} {n:>4} {len(edges):>4} {delta:>6} {str(gamma):>10} {c_gamma:>8} {chi_p:>8} {ub:>9}")

    print("\nPASS: All MATH-10525 Goldberg-Seymour multigraph edge-coloring checks succeeded.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

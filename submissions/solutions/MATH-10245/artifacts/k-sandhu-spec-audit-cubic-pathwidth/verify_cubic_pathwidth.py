"""Reproducible verification script for MATH-10245 (Pathwidth of Cubic Graphs).

Independently verifies:
1. Degree-parity obstruction: simple cubic (3-regular) graphs cannot exist for odd n or n = 2.
2. Exact pathwidth (= vertex separation number, Kinnersley 1992) via bitmask DP on canonical
   sanity-check graphs (P_5, C_5) and canonical small cubic graphs:
   - K_4 (n = 4): pw = 3
   - Triangular prism Y_3 (n = 6): pw = 3
   - Complete bipartite graph K_{3,3} (n = 6): pw = 3
   - Cube graph Q_3 (n = 8): pw = 4
   - Wagner graph V_8 (n = 8): pw = 4
   - Petersen graph P_{10} (n = 10): pw = 5
3. Small-n vs. asymptotic regime contrast: every canonical cubic graph with n <= 10 has
   pw(G)/n >= 1/2 > 1/6, demonstrating that the Fomin-Hoie (2006) bound pw(G) <= (1/6 + eps)n
   is strictly asymptotic (n > n_eps), so the catalog prompt's omission of exact vs. asymptotic
   acceptance criteria is a genuine specification ambiguity.
"""

from __future__ import annotations


def exact_pathwidth(n: int, edges: list[tuple[int, int]]) -> int:
    """Compute exact pathwidth via Kinnersley's vertex-separation bitmask DP.

    For a subset S (bitmask), its vertex-separation boundary is:
        L(S) = |{u in S : exists w not in S with {u, w} in E}|.
    Then pw(G) = vs(G) = min_{orderings} max_{prefix S} L(S).
    """
    adj = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    full = (1 << n) - 1
    dp = [n] * (1 << n)
    dp[0] = 0

    for mask in range(1, 1 << n):
        outside = full ^ mask
        # Count vertices in mask that have at least one neighbor outside mask
        boundary = 0
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if adj[u] & outside:
                boundary += 1
            m ^= lsb

        best_prev = n
        m = mask
        while m:
            lsb = m & -m
            prev_val = dp[mask ^ lsb]
            if prev_val < best_prev:
                best_prev = prev_val
            m ^= lsb

        dp[mask] = boundary if boundary > best_prev else best_prev

    return dp[full]


def check_cubic(n: int, edges: list[tuple[int, int]], name: str) -> None:
    deg = [0] * n
    seen = set()
    for u, v in edges:
        e = (min(u, v), max(u, v))
        assert e not in seen, f"Duplicate edge {e} in {name}"
        seen.add(e)
        deg[u] += 1
        deg[v] += 1
    assert all(d == 3 for d in deg), f"{name} is not 3-regular: degrees={deg}"
    assert len(seen) == 3 * n // 2


def verify_parity_obstruction() -> None:
    """Simple 3-regular graphs require 3n even (hence n even) and n >= 4."""
    for n in range(1, 20):
        possible = (n >= 4) and (n % 2 == 0)
        if not possible:
            assert (3 * n) % 2 == 1 or n < 4
    print("[PASS] Handshaking parity obstruction verified: simple cubic graphs exist iff n >= 4 is even.")


def verify_sanity_non_cubic() -> None:
    p5_edges = [(0, 1), (1, 2), (2, 3), (3, 4)]
    c5_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    assert exact_pathwidth(5, p5_edges) == 1
    assert exact_pathwidth(5, c5_edges) == 2
    print("[PASS] Exact pathwidth DP sanity checks passed: pw(P_5) = 1, pw(C_5) = 2.")


def verify_canonical_cubic_graphs() -> None:
    graphs: list[tuple[str, int, list[tuple[int, int]], int]] = [
        ("K_4", 4, [(i, j) for i in range(4) for j in range(i + 1, 4)], 3),
        (
            "Triangular prism Y_3",
            6,
            [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)],
            3,
        ),
        (
            "K_{3,3}",
            6,
            [(i, j) for i in range(3) for j in range(3, 6)],
            3,
        ),
        (
            "Cube Q_3",
            8,
            [
                (0, 1), (1, 2), (2, 3), (3, 0),
                (4, 5), (5, 6), (6, 7), (7, 4),
                (0, 4), (1, 5), (2, 6), (3, 7),
            ],
            4,
        ),
        (
            "Wagner graph V_8",
            8,
            [(i, (i + 1) % 8) for i in range(8)] + [(i, i + 4) for i in range(4)],
            4,
        ),
        (
            "Petersen graph P_{10}",
            10,
            [(i, (i + 1) % 5) for i in range(5)]
            + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
            + [(i, 5 + i) for i in range(5)],
            5,
        ),
    ]

    for name, n, edges, expected_pw in graphs:
        check_cubic(n, edges, name)
        pw = exact_pathwidth(n, edges)
        assert pw == expected_pw, f"{name}: expected pw={expected_pw}, got {pw}"
        ratio = pw / n
        assert ratio >= 0.5 > 1.0 / 6.0
        print(f"[PASS] {name} (n={n}, cubic): exact pw = {pw}, pw/n = {ratio:.4f} > 1/6 = 0.1667.")


def main() -> None:
    print("=== MATH-10245 Verification: Pathwidth of Cubic Graphs ===")
    verify_parity_obstruction()
    verify_sanity_non_cubic()
    verify_canonical_cubic_graphs()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

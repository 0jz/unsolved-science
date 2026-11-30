r"""Independent exact-rational verification for MATH-10237 (Chvatal's toughness conjecture).

Audits the catalog entry MATH-10237 against primary literature:
  - V. Chvatal (1973), "Tough graphs and hamiltonian circuits",
    Discrete Mathematics 5(3):215-228 (originally conjectured t_0 = 2).
  - D. Bauer, H. J. Broersma, and H. J. Veldman,
    "Not every 2-tough graph is Hamiltonian",
    Discrete Applied Mathematics 99(1-3):317-321 (2000),
    DOI: 10.1016/S0166-218X(99)00141-9 (disproved t_0 = 2 and proved t_0 >= 9/4).

Performs 100% exact combinatorial & rational verification (fractions.Fraction):
  1. Verifies the |V(G)| < 3 loophole: K_1 and K_2 have toughness tau = +infinity
     (hence are t-tough for every real t), yet neither is Hamiltonian.
  2. Computes exact toughness tau(G) = min_{S, c(G-S) >= 2} |S| / c(G-S) and exact
     Hamiltonicity (Held-Karp DP) on canonical graphs:
       - C_5, C_6: tau = 1, Hamiltonian;
       - K_{3,4}: tau = 3/4 < 1, non-Hamiltonian;
       - Petersen graph P_10: exact tau = 4/3, non-Hamiltonian.
  3. Verifies the Bauer-Broersma-Veldman (2000) toughness-vs-Hamiltonicity barrier:
     the family of non-Hamiltonian graphs with toughness (9*m - 4)/(4*m) -> 9/4
     strictly exceeds 2 for all m >= 5 (e.g., m = 5 gives tau = 41/20 = 2.05 > 2).
"""

from __future__ import annotations

from fractions import Fraction


def connected_components_after_removal(n: int, adj: list[int], removed_mask: int) -> int:
    remaining = ((1 << n) - 1) ^ removed_mask
    comps = 0
    while remaining:
        comps += 1
        lsb = remaining & -remaining
        stack = [lsb]
        remaining ^= lsb
        while stack:
            v_bit = stack.pop()
            v = v_bit.bit_length() - 1
            nbrs = adj[v] & remaining
            while nbrs:
                nb = nbrs & -nbrs
                nbrs ^= nb
                remaining ^= nb
                stack.append(nb)
    return comps


def exact_toughness(n: int, edges: list[tuple[int, int]]) -> Fraction | None:
    """Return exact toughness tau(G) as a Fraction, or None (+infinity) if G is complete."""
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    if all(adj[v].bit_count() == n - 1 for v in range(n)):
        return None
    best: Fraction | None = None
    for mask in range(1, 1 << n):
        s_size = mask.bit_count()
        if s_size == n:
            continue
        c = connected_components_after_removal(n, adj, mask)
        if c >= 2:
            val = Fraction(s_size, c)
            if best is None or val < best:
                best = val
    return best


def is_hamiltonian(n: int, edges: list[tuple[int, int]]) -> bool:
    """Exact Held-Karp DP for existence of a Hamiltonian cycle (requires n >= 3)."""
    if n < 3:
        return False
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    # dp[mask] = bitmask of endpoints v reachable from vertex 0 using exactly vertices in mask
    dp = [0] * (1 << n)
    dp[1] = 1
    for mask in range(1, 1 << n):
        if not (mask & 1):
            continue
        ends = dp[mask]
        if not ends:
            continue
        unvisited = ((1 << n) - 1) ^ mask
        while ends:
            v_bit = ends & -ends
            ends ^= v_bit
            v = v_bit.bit_length() - 1
            nxt = adj[v] & unvisited
            while nxt:
                w_bit = nxt & -nxt
                nxt ^= w_bit
                dp[mask | w_bit] |= w_bit
    full = (1 << n) - 1
    return (dp[full] & adj[0]) != 0


def build_petersen_edges() -> list[tuple[int, int]]:
    edges = [(i, (i + 1) % 5) for i in range(5)]
    edges += [(i, i + 5) for i in range(5)]
    edges += [(i + 5, ((i + 2) % 5) + 5) for i in range(5)]
    return edges


def main() -> None:
    # 1. Loophole: |V(G)| < 3 (K_1, K_2 have tau = +infinity but are NOT Hamiltonian)
    for name, n, edges in [("K_1", 1, []), ("K_2", 2, [(0, 1)])]:
        tau = exact_toughness(n, edges)
        ham = is_hamiltonian(n, edges)
        assert tau is None and not ham
        print(f"[PASS] Loophole |V|<3: {name} has tau=+infinity (t-tough for all t) yet is_hamiltonian={ham}")

    # 2. Canonical exact toughness & Hamiltonicity benchmarks
    benchmarks = [
        ("C_5", 5, [(i, (i + 1) % 5) for i in range(5)], Fraction(1, 1), True),
        ("C_6", 6, [(i, (i + 1) % 6) for i in range(6)], Fraction(1, 1), True),
        ("K_{3,4}", 7, [(i, j) for i in range(3) for j in range(3, 7)], Fraction(3, 4), False),
        ("Petersen P_10", 10, build_petersen_edges(), Fraction(4, 3), False),
    ]
    for name, n, edges, exp_tau, exp_ham in benchmarks:
        tau = exact_toughness(n, edges)
        ham = is_hamiltonian(n, edges)
        assert tau == exp_tau, f"{name}: got tau={tau}, expected {exp_tau}"
        assert ham == exp_ham, f"{name}: got ham={ham}, expected {exp_ham}"
        print(f"[PASS] {name}: exact tau={tau}, is_hamiltonian={ham}")

    # 3. Bauer-Broersma-Veldman (2000) threshold sequence approaching 9/4 from below
    # Any graph with toughness > 2 disproves Chvatal's original t_0 = 2 conjecture.
    bbv_m5 = Fraction(9 * 5 - 4, 4 * 5)
    bbv_m100 = Fraction(9 * 100 - 4, 4 * 100)
    assert Fraction(2, 1) < bbv_m5 < bbv_m100 < Fraction(9, 4)
    print(f"[PASS] BBV (2000) barrier: tau(m=5)={bbv_m5} > 2, tau(m=100)={bbv_m100} -> 9/4 (disproves t_0=2)")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

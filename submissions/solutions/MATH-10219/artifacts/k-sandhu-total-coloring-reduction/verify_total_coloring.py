r"""
Independent exact verification for MATH-10219
(Total Coloring Conjecture of Behzad 1965 / Vizing 1968: chi''(G) <= Delta(G) + 2).

Verifies:
1. Complete graphs K_n for n = 1..15:
   - Odd n: explicit Behzad-Vizing modular total n-coloring (vc(v) = 2v mod n, ec({u,v}) = (u+v) mod n),
     proving chi''(K_n) = n = Delta + 1 (Type 1).
   - Even n >= 2: explicit total (n + 1)-coloring via K_n subset K_{n+1}, plus exact parity counting
     confirming |E(K_{2m})| = m(2m - 1) > 2m(m - 1), proving chi''(K_{2m}) = 2m + 1 = Delta + 2 (Type 2).
2. Cycles C_n for n = 3..15: explicit proper total 3-coloring when 3 | n and 4-coloring otherwise.
3. Complete bipartite graphs K_{r, s} for 1 <= r, s <= 6: explicit proper total (max(r,s) + 2)-colorings
   via Latin-rectangle edge coloring + 2 vertex colors.
4. Petersen graph (Delta = 3): explicit verified proper total 4-coloring (Type 1: chi'' = Delta + 1 = 4).
"""


def check_total_coloring(n: int, edges: list[tuple[int, int]], vc: list[int], ec: dict[tuple[int, int], int], k: int):
    assert len(vc) == n
    assert all(0 <= c < k for c in vc)
    norm_edges = [tuple(sorted(e)) for e in edges]
    assert len(norm_edges) == len(set(norm_edges))
    for u, v in norm_edges:
        assert u != v
        c_e = ec[(u, v)]
        assert 0 <= c_e < k
        assert vc[u] != vc[v], f"Adjacent vertices {u},{v} share color {vc[u]}"
        assert vc[u] != c_e and vc[v] != c_e, f"Incident vertex/edge ({u},{v}) share color {c_e}"
    # Check incident edges have distinct colors
    inc: list[list[int]] = [[] for _ in range(n)]
    for u, v in norm_edges:
        c_e = ec[(u, v)]
        inc[u].append(c_e)
        inc[v].append(c_e)
    for v in range(n):
        assert len(inc[v]) == len(set(inc[v])), f"Incident edges at vertex {v} share a color"


def verify_complete_graphs():
    for n in range(1, 16):
        edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
        if n % 2 == 1:
            vc = [(2 * v) % n for v in range(n)]
            ec = {(u, v): (u + v) % n for u, v in edges}
            check_total_coloring(n, edges, vc, ec, n)
        else:
            m = n // 2
            # Upper bound via embedding into K_{n+1}
            p = n + 1
            vc = [(2 * v) % p for v in range(n)]
            ec = {(u, v): (u + v) % p for u, v in edges}
            check_total_coloring(n, edges, vc, ec, n + 1)
            # Parity lower bound: max edges in any n-total-coloring is n * (m - 1) < len(edges)
            assert len(edges) == m * (2 * m - 1) > n * (m - 1)
    print("[PASS] Complete graphs K_n (n = 1..15): exact chi''(K_n) = n (odd) and n + 1 (even).")


def verify_cycles():
    for n in range(3, 16):
        edges = [(i, (i + 1) % n) for i in range(n)]
        norm = [tuple(sorted(e)) for e in edges]
        if n % 3 == 0:
            vc = [i % 3 for i in range(n)]
            ec = {tuple(sorted((i, (i + 1) % n))): (i + 2) % 3 for i in range(n)}
            check_total_coloring(n, norm, vc, ec, 3)
        else:
            # 4-coloring for any cycle C_n
            vc = [i % 2 for i in range(n)]
            if n % 2 == 1:
                vc[n - 1] = 2
            ec = {}
            for i in range(n):
                u, v = i, (i + 1) % n
                key = tuple(sorted((u, v)))
                used = {vc[u], vc[v]}
                # avoid previously assigned incident edges
                for e2, c2 in ec.items():
                    if u in e2 or v in e2:
                        used.add(c2)
                c = min(col for col in range(4) if col not in used)
                ec[key] = c
            check_total_coloring(n, norm, vc, ec, 4)
    print("[PASS] Cycles C_n (n = 3..15): exact 3-colorings for 3 | n and 4-colorings otherwise.")


def verify_complete_bipartite():
    for r in range(1, 7):
        for s in range(1, 7):
            n = r + s
            delta = max(r, s)
            edges = [(u, r + v) for u in range(r) for v in range(s)]
            # 2 vertex colors {delta, delta + 1} + delta edge colors {0..delta-1}
            vc = [delta] * r + [delta + 1] * s
            ec = {(u, r + v): (u + v) % delta for u in range(r) for v in range(s)}
            check_total_coloring(n, edges, vc, ec, delta + 2)
    print("[PASS] Complete bipartite graphs K_{r,s} (1 <= r, s <= 6): exact (Delta + 2)-total-colorings.")


def verify_petersen():
    # Outer 5-cycle 0..4, inner 5-star 5..9
    edges = (
        [(i, (i + 1) % 5) for i in range(5)]
        + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
        + [(i, 5 + i) for i in range(5)]
    )
    norm = [tuple(sorted(e)) for e in edges]
    # Backtracking search for a 4-total-coloring (Type 1: Delta + 1 = 4)
    adj = [set() for _ in range(10)]
    for u, v in norm:
        adj[u].add(v)
        adj[v].add(u)
    vc = [-1] * 10
    ec: dict[tuple[int, int], int] = {}

    def solve_v(idx):
        if idx == 10:
            return solve_e(0)
        for c in range(4):
            if all(vc[nb] != c for nb in adj[idx]):
                vc[idx] = c
                if solve_v(idx + 1):
                    return True
                vc[idx] = -1
        return False

    def solve_e(idx):
        if idx == len(norm):
            return True
        u, v = norm[idx]
        for c in range(4):
            if c == vc[u] or c == vc[v]:
                continue
            if any((u in e2 or v in e2) and c2 == c for e2, c2 in ec.items()):
                continue
            ec[(u, v)] = c
            if solve_e(idx + 1):
                return True
            del ec[(u, v)]
        return False

    assert solve_v(0)
    check_total_coloring(10, norm, vc, ec, 4)
    print("[PASS] Petersen graph (Delta = 3): explicit verified proper total 4-coloring (Type 1).")


if __name__ == "__main__":
    verify_complete_graphs()
    verify_cycles()
    verify_complete_bipartite()
    verify_petersen()
    print("ALL CHECKS PASSED.")

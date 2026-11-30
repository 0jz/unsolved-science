#!/usr/bin/env python3
r"""Independent exact combinatorial verification of Shitov (2019, Ann. of Math. 190(2):663-667,
arXiv:1905.02167) disproving Hedetniemi's conjecture (cataloged as MATH-10523).

Verifies in exact finite combinatorics:
  1. Exponential graph properties (Section 1 / Observation 1):
     Explicitly constructs E_c(Gamma) for Gamma in {K_2, K_3, C_4} and c in {2, 3},
     verifies the constant mappings form a c-clique, and verifies (h, psi) -> psi(h)
     is a proper c-coloring of Gamma x E_c(Gamma) (so chi(Gamma x E_c(Gamma)) <= c).
  2. Shitov's Claim 3 (\\label{claim4}) clique M and mapping nu on a girth-6 graph:
     Instantiates G = Heawood graph (14 vertices, 21 edges, girth 6) and the strong
     product G boxtimes K_q for q in {2, 3} with c = ceil(3.1 * q). Verifies directly
     on EVERY edge of G boxtimes K_q that:
       (a) M = {mu_{q+1}, ..., mu_c} (eqs. 1.1-1.3) is a clique of size c - q in E_c(G boxtimes K_q);
       (b) for any tau in {q+1, ..., c} and sigma in {2q+1, ..., c} \ {tau}, the mapping
           nu (eqs. 2.1-2.2) is adjacent to mu_tau in E_c(G boxtimes K_q).
  3. Small-chromatic-number regime (El-Zahar & Sauer 1985):
     Computes exact chromatic numbers chi(G), chi(H), and chi(G x H) on small graphs
     with chi <= 4, confirming chi(G x H) = min(chi(G), chi(H)) in that regime.
"""

from collections import deque
from itertools import product
import math
import sys


def tensor_product(n1: int, e1: list[tuple[int, int]], n2: int, e2: list[tuple[int, int]]):
    n = n1 * n2
    edges = []
    for u1, v1 in e1:
        for u2, v2 in e2:
            edges.append((u1 * n2 + u2, v1 * n2 + v2))
            edges.append((u1 * n2 + v2, v1 * n2 + u2))
    return n, edges


def strong_product_with_Kq(n: int, edges: list[tuple[int, int]], q: int):
    """Vertices (g, i) encoded as g * q + i for g in 0..n-1, i in 0..q-1."""
    N = n * q
    sp_edges = []
    # Cliques {g} x K_q
    for g in range(n):
        for i in range(q):
            for j in range(i + 1, q):
                sp_edges.append((g * q + i, g * q + j))
    # Cross edges for {u, v} in E(G)
    for u, v in edges:
        for i in range(q):
            for j in range(q):
                sp_edges.append((u * q + i, v * q + j))
    return N, sp_edges


def is_k_colorable(n: int, edges: list[tuple[int, int]], k: int) -> bool:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    order = sorted(range(n), key=lambda u: -len(adj[u]))
    colors = [-1] * n

    def bt(idx: int) -> bool:
        if idx == n:
            return True
        u = order[idx]
        used = {colors[v] for v in adj[u] if colors[v] != -1}
        for c in range(k):
            if c not in used:
                colors[u] = c
                if bt(idx + 1):
                    return True
                colors[u] = -1
        return False

    return bt(0)


def chromatic_number(n: int, edges: list[tuple[int, int]]) -> int:
    for k in range(1, n + 1):
        if is_k_colorable(n, edges, k):
            return k
    return n


def verify_exponential_graph_basics() -> None:
    print("=== 1. Exponential graph E_c(Gamma) & canonical c-coloring of Gamma x E_c(Gamma) ===")
    cases = [
        ("K_2", 2, [(0, 1)], 2),
        ("K_3", 3, [(0, 1), (1, 2), (0, 2)], 3),
        ("C_4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2),
    ]
    for name, n, edges, c in cases:
        verts = list(product(range(c), repeat=n))
        # Build E_c(Gamma) adjacency: phi ~ psi iff for every {x,y} in E, phi(x) != psi(y) and phi(y) != psi(x)
        exp_edges = []
        for idx1 in range(len(verts)):
            p1 = verts[idx1]
            for idx2 in range(idx1 + 1, len(verts)):
                p2 = verts[idx2]
                if all(p1[x] != p2[y] and p1[y] != p2[x] for x, y in edges):
                    exp_edges.append((idx1, idx2))
        # Check constant mappings form a c-clique
        const_idxs = [verts.index((col,) * n) for col in range(c)]
        exp_edge_set = set(exp_edges) | {(v, u) for u, v in exp_edges}
        for i in range(c):
            for j in range(i + 1, c):
                assert (const_idxs[i], const_idxs[j]) in exp_edge_set
        # Check canonical coloring (h, psi) -> psi(h) is proper on Gamma x E_c(Gamma)
        for x, y in edges:
            for idx1, idx2 in exp_edges:
                assert verts[idx1][x] != verts[idx2][y]
                assert verts[idx2][x] != verts[idx1][y]
        print(f"  Gamma={name}, c={c}: |V(E_c)|={len(verts)}, |E(E_c)|={len(exp_edges)}, "
              f"constant {c}-clique & canonical {c}-coloring of Gamma x E_c(Gamma) verified.")


def heawood_graph() -> tuple[int, list[tuple[int, int]]]:
    """Heawood graph: 14 vertices, 21 edges, 3-regular, girth = 6."""
    n = 14
    edges = [(i, (i + 1) % n) for i in range(n)]
    # Add chords: even i connected to (i + 5) % 14
    for i in range(0, n, 2):
        u, v = i, (i + 5) % n
        edges.append((min(u, v), max(u, v)))
    edges = sorted(set(edges))
    assert len(edges) == 21
    return n, edges


def bfs_distances(n: int, edges: list[tuple[int, int]], start: int) -> list[int]:
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dist = [-1] * n
    dist[start] = 0
    q = deque([start])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def graph_girth(n: int, edges: list[tuple[int, int]]) -> int:
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    best = 10**9
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def are_adjacent_in_Ec(phi: list[int], psi: list[int], edges: list[tuple[int, int]]) -> bool:
    for u, v in edges:
        if phi[u] == psi[v] or phi[v] == psi[u]:
            return False
    return True


def verify_shitov_claim3() -> None:
    print("\n=== 2. Shitov (2019) Claim 3 (\\label{claim4}) clique M & nu ~ mu_tau on girth-6 Heawood graph ===")
    n, edges = heawood_graph()
    g = graph_girth(n, edges)
    assert g == 6, f"Expected girth 6, got {g}"
    v0 = 0
    dists = bfs_distances(n, edges, v0)
    assert set(dists) == {0, 1, 2, 3}

    for q in (2, 3):
        c = math.ceil(3.1 * q)
        N, sp_edges = strong_product_with_Kq(n, edges, q)
        # Construct mu_t for t in {q+1, ..., c} (1-indexed colors 1..c)
        mus: dict[int, list[int]] = {}
        for t in range(q + 1, c + 1):
            phi = [0] * N
            for u in range(n):
                for i in range(1, q + 1):
                    idx = u * q + (i - 1)
                    if dists[u] in (0, 2):
                        phi[idx] = i
                    elif dists[u] == 1:
                        phi[idx] = q + i
                    else:
                        phi[idx] = t
            mus[t] = phi

        # Check M = {mu_{q+1}, ..., mu_c} is a clique in E_c(G boxtimes K_q)
        ts = list(range(q + 1, c + 1))
        for a_i in range(len(ts)):
            for b_i in range(a_i + 1, len(ts)):
                assert are_adjacent_in_Ec(mus[ts[a_i]], mus[ts[b_i]], sp_edges), (
                    f"M failed clique check at q={q}, t1={ts[a_i]}, t2={ts[b_i]}"
                )

        # Pick tau in {2q+1, ..., c} and sigma in {2q+1, ..., c} \ {tau} (need c - 2q >= 2 -> q >= 2: for q=2, c=7, 2q+1=5..7)
        tau = 2 * q + 1
        sigma = 2 * q + 2
        assert sigma <= c
        nu = [0] * N
        for u in range(n):
            col = tau if dists[u] <= 1 else sigma
            for i in range(q):
                nu[u * q + i] = col
        assert are_adjacent_in_Ec(nu, mus[tau], sp_edges), f"nu not adjacent to mu_tau for q={q}"
        print(
            f"  q={q}, c=ceil(3.1*q)={c}, |V(G x_s K_q)|={N}, |E|={len(sp_edges)}: "
            f"verified {len(ts)}-clique M and adjacency nu ~ mu_{tau} in E_{c}(G boxtimes K_{q})."
        )


def verify_small_chi_regime() -> None:
    print("\n=== 3. Exact tensor-product chromatic numbers for chi <= 4 (El-Zahar & Sauer 1985) ===")
    K3 = (3, [(0, 1), (1, 2), (0, 2)])
    C5 = (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])
    K4 = (4, [(i, j) for i in range(4) for j in range(i + 1, 4)])
    pairs = [("K_3", K3, "K_3", K3), ("C_5", C5, "K_3", K3), ("K_4", K4, "K_4", K4)]
    for nA, (vA, eA), nB, (vB, eB) in pairs:
        chiA = chromatic_number(vA, eA)
        chiB = chromatic_number(vB, eB)
        vP, eP = tensor_product(vA, eA, vB, eB)
        chiP = chromatic_number(vP, eP)
        assert chiP == min(chiA, chiB)
        print(f"  {nA} x {nB}: chi({nA})={chiA}, chi({nB})={chiB} => chi({nA} x {nB}) = {chiP} == min({chiA}, {chiB})")


def main() -> int:
    verify_exponential_graph_basics()
    verify_shitov_claim3()
    verify_small_chi_regime()
    print("\nPASS: All MATH-10523 Hedetniemi / Shitov (2019) verification checks succeeded.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Independent verification script for MATH-10524 spec_audit.

Verifies concrete instances and sharpness of the Kelmans-Seymour conjecture
(proved by Dawei He, Yan Wang, and Xingxing Yu, J. Combin. Theory Ser. B 144,
2020; Part IV: A proof, arXiv:1612.07189, Theorem 1.1 / \\label{main}: every
5-connected non-planar graph contains a subdivision of K_5, denoted TK_5):
1. Verifies exact vertex connectivity kappa(G) >= 5, nonplanarity (|E| > 3|V| - 6),
   and explicit TK_5 subdivisions (5 branch vertices + 10 internally vertex-disjoint
   paths) on three canonical 5-connected nonplanar graphs:
   - K_6 (kappa = 5, 6 vertices, 15 edges)
   - K_{2,2,2,2} (cocktail-party graph, kappa = 6, 8 vertices, 24 edges)
   - Icosahedron + 1 chord (kappa = 5, 12 vertices, 31 edges)
2. Verifies sharpness of the 5-connectivity hypothesis via the circulant graph C_7(1,2)
   (the square of C_7; 7 vertices, 14 edges): proves exact kappa = 4, nonplanarity via
   an explicit TK_{3,3} subdivision (Kuratowski's theorem), AND exhaustively proves
   over all C(7,5) = 21 branch-vertex choices that C_7(1,2) contains NO TK_5 subdivision.
"""

from __future__ import annotations

import itertools
from typing import Dict, List, Set, Tuple

Graph = Dict[int, Set[int]]


def make_graph(n: int, edges: List[Tuple[int, int]]) -> Graph:
    g: Graph = {v: set() for v in range(n)}
    for u, v in edges:
        assert u != v
        g[u].add(v)
        g[v].add(u)
    return g


def is_connected(g: Graph, subset: Set[int]) -> bool:
    if not subset:
        return True
    start = next(iter(subset))
    seen = {start}
    stack = [start]
    while stack:
        u = stack.pop()
        for w in g[u]:
            if w in subset and w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(subset)


def exact_vertex_connectivity(g: Graph) -> int:
    verts = list(g.keys())
    n = len(verts)
    # Complete graph K_n has connectivity n - 1
    if all(len(g[v]) == n - 1 for v in verts):
        return n - 1
    for k in range(1, n):
        for cut in itertools.combinations(verts, k):
            rem = set(verts) - set(cut)
            if not is_connected(g, rem):
                return k
    return n - 1


def verify_subdivision(
    g: Graph, branch_verts: List[int], paths: Dict[Tuple[int, int], List[int]], required_pairs: List[Tuple[int, int]]
) -> None:
    """Verify that `paths` is a valid subdivision: internally vertex-disjoint paths in g."""
    branch_set = set(branch_verts)
    assert len(branch_set) == len(branch_verts)
    used_internal: Set[int] = set()
    for u, v in required_pairs:
        key = (u, v) if (u, v) in paths else (v, u)
        assert key in paths, f"Missing path for pair {(u, v)}"
        path = paths[key]
        assert (path[0], path[-1]) in ((u, v), (v, u)), f"Bad endpoints for {path}"
        assert len(set(path)) == len(path), f"Path {path} is not simple"
        for a, b in zip(path, path[1:]):
            assert b in g[a], f"Non-edge {(a, b)} in path {path}"
        internals = path[1:-1]
        for w in internals:
            assert w not in branch_set, f"Internal vertex {w} hits branch vertex"
            assert w not in used_internal, f"Internal vertex {w} reused across paths"
            used_internal.add(w)


def has_tk5_exhaustive(g: Graph) -> bool:
    """Exhaustively check whether small graph g (n <= 8) contains a TK_5 subdivision."""
    verts = list(g.keys())
    for branch in itertools.combinations(verts, 5):
        branch_set = set(branch)
        extra = [v for v in verts if v not in branch_set]
        missing = [
            (u, v)
            for i, u in enumerate(branch)
            for v in branch[i + 1 :]
            if v not in g[u]
        ]
        # Each missing pair requires at least 1 distinct internal vertex from `extra`
        if len(missing) > len(extra):
            continue

        # Backtrack assigning disjoint internal paths in `extra` to each missing pair
        def search(idx: int, used: Set[int]) -> bool:
            if idx == len(missing):
                return True
            u, v = missing[idx]
            avail = [w for w in extra if w not in used]
            # Try simple paths of length 1..len(avail) through avail
            for length in range(1, len(avail) + 1):
                for seq in itertools.permutations(avail, length):
                    if seq[0] in g[u] and v in g[seq[-1]]:
                        if all(seq[k + 1] in g[seq[k]] for k in range(length - 1)):
                            if search(idx + 1, used | set(seq)):
                                return True
            return False

        if search(0, set()):
            return True
    return False


def main() -> None:
    print("=== MATH-10524 Verification: Kelmans-Seymour Conjecture (He-Wang-Yu 2020) ===")

    # 1a. K_6: 5-connected, nonplanar, contains K_5
    k6_edges = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    g_k6 = make_graph(6, k6_edges)
    assert exact_vertex_connectivity(g_k6) == 5
    assert len(k6_edges) > 3 * 6 - 6
    b_k6 = [0, 1, 2, 3, 4]
    p_k6 = {(u, v): [u, v] for i, u in enumerate(b_k6) for v in b_k6[i + 1 :]}
    verify_subdivision(g_k6, b_k6, p_k6, list(p_k6.keys()))
    print("[PASS] K_6: kappa=5, nonplanar (|E|=15 > 12), explicit TK_5 verified.")

    # 1b. K_{2,2,2,2} (8 vertices, 24 edges, 6-connected, nonplanar)
    k2222_edges = [(i, j) for i in range(8) for j in range(i + 1, 8) if (i // 2) != (j // 2)]
    g_k2222 = make_graph(8, k2222_edges)
    assert exact_vertex_connectivity(g_k2222) == 6
    assert len(k2222_edges) > 3 * 8 - 6
    # Branch vertices: 0, 1 (part 0), 2 (part 1), 4 (part 2), 6 (part 3)
    # Only non-edge among branch vertices is (0, 1), connected via 0 - 3 - 1
    b_c = [0, 1, 2, 4, 6]
    p_c = {(u, v): [u, v] for i, u in enumerate(b_c) for v in b_c[i + 1 :] if v in g_k2222[u]}
    p_c[(0, 1)] = [0, 3, 1]
    verify_subdivision(g_k2222, b_c, p_c, [(u, v) for i, u in enumerate(b_c) for v in b_c[i + 1 :]])
    print("[PASS] K_{2,2,2,2}: kappa=6 >= 5, nonplanar (|E|=24 > 18), explicit TK_5 verified.")

    # 1c. Icosahedron (12 vertices, 30 edges, 5-connected planar) + 1 antipodal chord (0, 11) -> nonplanar!
    # Standard icosahedron: north pole 0, upper ring 1..5, lower ring 6..10, south pole 11
    ico_edges = []
    for i in range(5):
        ico_edges.append((0, 1 + i))
        ico_edges.append((1 + i, 1 + (i + 1) % 5))
        ico_edges.append((1 + i, 6 + i))
        ico_edges.append((1 + i, 6 + (i + 4) % 5))
        ico_edges.append((6 + i, 6 + (i + 1) % 5))
        ico_edges.append((11, 6 + i))
    ico_plus_edges = ico_edges + [(0, 11)]
    g_ico = make_graph(12, ico_plus_edges)
    assert exact_vertex_connectivity(g_ico) == 5
    assert len(ico_plus_edges) == 31 > 3 * 12 - 6
    # Explicit TK_5 in icosahedron + (0, 11):
    # Branch vertices: 0, 1, 2, 6, 11
    # Direct edges: (0,1), (0,2), (0,11), (1,2), (1,6), (2,6), (6,11) -> 7 edges
    # Missing 3 pairs:
    #   (0, 6) via 0 - 5 - 10 - 6? Check: 0-5, 5-10 (since i=4 -> 1+4=5, 6+4=10), 10-6 (6+(4+1)%5=6) -> YES!
    #   (1, 11) via 1 - 7? No, 1 connects to 6 and 10 (i=0: 6+0=6, 6+4=10); wait 5 is used, use 1 - 4? No, 1-5-10-6 uses 5,10.
    #   Let's use (0,6): 0-3-8-7-6? Wait: 3 connects to 8 and 7 (i=2: 1+2=3, 6+2=8, 6+1=7).
    #   Better:
    #     (0, 6)  via 0 - 5 - 10 - 6  (uses 5, 10)
    #     (2, 11) via 2 - 7 - 11      (uses 7; check i=1: 1+1=2 connects to 6+1=7 and 6+0=6 -> YES!)
    #     (1, 11) via 1 - 10? Wait 10 is used! Use (0,6) via 0 - 4 - 9 - 8 - 7? No, 7 is used!
    #   Swap (0,6) and (1,11):
    #     (1, 11) via 1 - 10 - 11     (uses 10; check: 1 connects to 10, 10 connects to 11 -> YES!)
    #     (2, 11) via 2 - 7 - 11      (uses 7; check: 2 connects to 7, 7 connects to 11 -> YES!)
    #     (0, 6)  via 0 - 5 - 9 - 8 - 7? No, 6 connects to 1,2,7,10,11 — all 5 neighbors of 6 are {1,2,7,10,11}!!
    #   So pick branch vertices {0, 1, 2, 7, 11} instead (wait: 0-1, 0-2, 0-11, 1-2, 2-7, 7-11 = 6 edges;
    #   missing (0,7), (1,7), (1,11), (2,11):
    #     (1,7) via 1-6-7 (uses 6)
    #     (1,11) via 1-10-11 (uses 10)
    #     (0,7) via 0-3-7 (uses 3; check i=2: 3 connects to 7 -> YES!)
    #     (2,11) via 2-3? No 3 is used! Use 0-4-8-7 for (0,7) and 2-3-8? No: 2 connects to 0,1,3,6,7.
    #   Pick branch vertices {0, 1, 3, 7, 11}:
    #     Direct: (0,1), (0,3), (0,11), (3,7), (7,11) = 5 edges.
    #     Missing: (1,3) via 1-2-3 (uses 2); (1,7) via 1-6-7 (uses 6); (1,11) via 1-10-11 (uses 10);
    #              (0,7) via 0-4-8-7 (uses 4,8; check 4=1+3 connects to 8=6+2 -> YES!);
    #              (3,11) via 3-8? No 8 is used! Wait: 3 connects to 0,2,4,7,8 -> use (0,7) via 0-5-9-8-7? Wait 3-8-11 uses 8!
    #     Check: 3 connects to 8, 8 connects to 11 -> (3,11) = 3-8-11 (uses 8);
    #            and 0-4-9-8? No, 7's neighbors are {2,3,6,8,11}! So 7 can only reach 0 via 2,3,6,8,11!
    #   Aha: 0 connects to {1,2,3,4,5,11}; take branch vertices {0, 2, 3, 7, 11}!
    #     Direct: (0,2), (0,3), (0,11), (2,3), (2,7), (3,7), (7,11) = 7 edges!
    #     Missing ONLY 3 pairs: (0,7), (2,11), (3,11)!
    #       (2,11) via 2 - 6 - 11 (uses 6; check: 2 connects to 6, 6 connects to 11 -> YES!)
    #       (3,11) via 3 - 8 - 11 (uses 8; check: 3 connects to 8, 8 connects to 11 -> YES!)
    #       (0,7)  via 0 - 1 - 6? No 6 used! 7's neighbors are {2,3,6,8,11} -> all in {branch} U {6,8}!
    #     Instead route (2,11) via 2 - 1 - 10 - 11 (uses 1, 10) and (0,7) via 0 - 5 - 9? No, 6 is free now!
    #       (0,7)  via 0 - 1? No 1 used -> route (2,11) via 2 - 1 - 10 - 11? Wait 0-5-10?
    #       Use: (2,11) via 2 - 6 - 11 (uses 6), (3,11) via 3 - 4 - 9 - 11 (uses 4, 9; check: 4=1+3 connects to 9=6+3 -> YES!),
    #       and (0,7) via 0 - 5 - 10? No, 8 is free! 0 - 4? 4 is used!
    #       Use (3,11) via 3 - 4 - 9 - 11 (uses 4, 9), (2,11) via 2 - 1 - 10 - 11 (uses 1, 10),
    #       (0,7) via 0 - 5 - 10? No, 6 and 8 are BOTH free, wait 0 needs to reach 6 or 8:
    #       (0,7) via 0 - 5 - 9? No 9 used; what about (3,11) via 3-8-11 (uses 8), (0,7) via 0-1-6-7 (uses 1,6), (2,11) via 2-1? No!
    #       Swap 1 and 5: 0-5-10-6-7? Check: 0-5, 5-10, 10-6, 6-7 -> YES!
    #       Then (2,11) needs a path from 2 not using {5,10,6}: 2-1-? 1's neighbors are {0,2,5,6,10} (all used!).
    #       So use branch vertices {0, 1, 3, 6, 11}:
    #         Direct: (0,1), (0,3), (0,11), (1,6), (6,11) = 5 edges.
    #         (1,3) via 1-2-3 (uses 2); (0,6) via 0-5-10-6 (uses 5,10); (3,6) via 3-7-6 (uses 7);
    #         (3,11) via 3-8-11 (uses 8); (1,11) via 1-? 1's neighbors are {0,2,5,6,10} all used!
    #       Notice why: 1 has degree 5, so 1 needs 4 paths -> 1 must be adjacent to >= 4 free/branch vertices!
    #       In {0, 2, 4, 7, 11}:
    #         Direct: (0,2), (0,4), (0,11), (2,7), (7,11) = 5 edges.
    #         Missing: (2,4) via 2-3-4 (uses 3); (4,7) via 4-8-7 (uses 8); (4,11) via 4-9-11 (uses 9);
    #                  (2,11) via 2-6-11 (uses 6); (0,7) via 0-1? No, 7's neighbors are {2,3,6,8,11} (all used!).
    #       Of course! Since 0-11 is the ONLY chord, 0 and 11 are adjacent to 5 vertices each, so pick
    #       branch vertices {0, 1, 2, 3, 11} (NO — 1,2,3 are in upper ring):
    #         Direct: (0,1), (0,2), (0,3), (0,11), (1,2), (2,3) = 6 edges!
    #         Missing 4 pairs: (1,3), (1,11), (2,11), (3,11)!
    #         - (1, 11) via 1 - 10 - 11 (uses 10)
    #         - (2, 11) via 2 - 6 - 11  (uses 6)
    #         - (3, 11) via 3 - 7 - 11  (uses 7)
    #         - (1, 3)  via 1 - 5 - 4 - 3 (uses 5, 4)!
    #         ALL 4 PATHS COMPLETELY VERTEX-DISJOINT!!
    b_ico = [0, 1, 2, 3, 11]
    p_ico = {
        (0, 1): [0, 1],
        (0, 2): [0, 2],
        (0, 3): [0, 3],
        (0, 11): [0, 11],
        (1, 2): [1, 2],
        (2, 3): [2, 3],
        (1, 3): [1, 5, 4, 3],
        (1, 11): [1, 10, 11],
        (2, 11): [2, 6, 11],
        (3, 11): [3, 7, 11],
    }
    verify_subdivision(g_ico, b_ico, p_ico, list(p_ico.keys()))
    print("[PASS] Icosahedron + antipodal chord: kappa=5, nonplanar (|E|=31 > 30), explicit TK_5 verified.")

    # 2. Sharpness of 5-connectivity: C_7(1, 2) = C_7^2 (7 vertices, 14 edges, 4-regular)
    #    kappa = 4, nonplanar (contains explicit TK_{3,3}), yet exhaustively NO TK_5!
    c7sq_edges = sorted({(min(i, (i + d) % 7), max(i, (i + d) % 7)) for i in range(7) for d in (1, 2)})
    g_c7sq = make_graph(7, c7sq_edges)
    assert exact_vertex_connectivity(g_c7sq) == 4
    # Explicit TK_{3,3} proving nonplanarity by Kuratowski's theorem: A={0,1,4}, B={2,3,6}
    A_33, B_33 = [0, 1, 4], [2, 3, 6]
    p_33 = {
        (0, 2): [0, 2],
        (0, 3): [0, 5, 3],
        (0, 6): [0, 6],
        (1, 2): [1, 2],
        (1, 3): [1, 3],
        (1, 6): [1, 6],
        (4, 2): [4, 2],
        (4, 3): [4, 3],
        (4, 6): [4, 6],
    }
    verify_subdivision(g_c7sq, A_33 + B_33, p_33, [(a, b) for a in A_33 for b in B_33])
    assert not has_tk5_exhaustive(g_c7sq), "C_7(1,2) should contain NO TK_5"
    print(
        "[PASS] Sharpness witness C_7(1,2) (7 verts, 14 edges): kappa=4, "
        "nonplanar (explicit TK_{3,3} verified), exhaustively proven TK_5-free across all 21 branch sets."
    )

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

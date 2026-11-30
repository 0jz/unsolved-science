#!/usr/bin/env python3
"""Independent verification script for MATH-10522 spec_audit.

Verifies Ringel's conjecture (proved for all sufficiently large n by Montgomery,
Pokrovskiy, and Sudakov, GAFA 31:663-720, 2021, arXiv:2001.02665, Theorem 1.2)
via the Kotzig-Rosa rainbow-copy / graceful-labeling cyclic shift mechanism
(main.tex Section 1) on EVERY non-isomorphic tree with n edges for n = 1..6:
1. Generates all non-isomorphic trees on n+1 vertices for n = 1..6 and confirms
   counts match OEIS A000055: [1, 1, 2, 3, 6, 11] (24 trees total).
2. For each tree T, finds an explicit graceful labeling f: V(T) -> {0..n} (which
   is a rainbow copy of T in the Near-Distance coloring of K_{2n+1}).
3. Constructs all 2n+1 cyclic shifts T_0, ..., T_{2n} mod (2n+1) and verifies
   they partition the entire edge set E(K_{2n+1}) into 2n+1 edge-disjoint
   isomorphic copies of T.
"""

from __future__ import annotations

from typing import Dict, List, Optional, Set, Tuple

Edge = Tuple[int, int]


def canonical_tree_code(n_verts: int, edges: List[Edge]) -> str:
    """Compute AHU canonical rooted code (minimum over centers) to deduplicate trees up to isomorphism."""
    adj: List[List[int]] = [[] for _ in range(n_verts)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    def encode(u: int, parent: int) -> str:
        children = sorted(encode(v, u) for v in adj[u] if v != parent)
        return "(" + "".join(children) + ")"

    return min(encode(r, -1) for r in range(n_verts))


def generate_all_trees(n_edges: int) -> List[List[Edge]]:
    """Generate all non-isomorphic trees on n_edges + 1 vertices."""
    if n_edges == 0:
        return [[]]
    prev_trees = generate_all_trees(n_edges - 1)
    seen: Set[str] = set()
    result: List[List[Edge]] = []
    new_v = n_edges
    for tree in prev_trees:
        for attach in range(n_edges):
            cand = tree + [(attach, new_v)]
            code = canonical_tree_code(n_edges + 1, cand)
            if code not in seen:
                seen.add(code)
                result.append(cand)
    return result


def find_graceful_labeling(n_edges: int, edges: List[Edge]) -> Optional[List[int]]:
    """Find a graceful labeling f: {0..n_edges} -> {0..n_edges} with {|f(u)-f(v)|} = {1..n_edges}."""
    n_verts = n_edges + 1
    adj: List[List[int]] = [[] for _ in range(n_verts)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    # Order vertices by BFS from a high-degree vertex for fast backtracking
    start = max(range(n_verts), key=lambda v: len(adj[v]))
    order = [start]
    visited = {start}
    idx = 0
    while idx < len(order):
        u = order[idx]
        idx += 1
        for v in adj[u]:
            if v not in visited:
                visited.add(v)
                order.append(v)

    label = [-1] * n_verts
    used_labels = [False] * n_verts
    used_diffs = [False] * (n_verts)

    def backtrack(pos: int) -> bool:
        if pos == n_verts:
            return True
        u = order[pos]
        placed_nbrs = [v for v in adj[u] if label[v] != -1]
        for val in range(n_verts):
            if used_labels[val]:
                continue
            new_diffs = []
            ok = True
            for v in placed_nbrs:
                d = abs(val - label[v])
                if used_diffs[d] or d in new_diffs:
                    ok = False
                    break
                new_diffs.append(d)
            if not ok:
                continue
            label[u] = val
            used_labels[val] = True
            for d in new_diffs:
                used_diffs[d] = True
            if backtrack(pos + 1):
                return True
            label[u] = -1
            used_labels[val] = False
            for d in new_diffs:
                used_diffs[d] = False
        return False

    return label if backtrack(0) else None


def nd_color(u: int, v: int, mod: int) -> int:
    """Near-Distance (ND-)colouring of K_{2n+1} from Montgomery-Pokrovskiy-Sudakov Section 1."""
    diff = abs(u - v)
    return min(diff, mod - diff)


def verify_ringel_cyclic_decomposition(n_edges: int, edges: List[Edge], label: List[int]) -> None:
    """Verify rainbow property in ND-colored K_{2n+1} and exact edge-disjoint cyclic decomposition."""
    mod = 2 * n_edges + 1
    assert sorted(label) == list(range(n_edges + 1)), "Labeling must be a bijection onto {0..n}"

    # Verify rainbow copy in ND-colored K_{2n+1}
    base_edges = []
    colors = set()
    for u, v in edges:
        lu, lv = label[u], label[v]
        e = (min(lu, lv), max(lu, lv))
        base_edges.append(e)
        colors.add(nd_color(lu, lv, mod))
    assert colors == set(range(1, n_edges + 1)), f"Not rainbow in ND-colored K_{mod}: {colors}"

    # Verify 2n+1 cyclic shifts partition E(K_{2n+1})
    covered: Set[Edge] = set()
    for shift in range(mod):
        shifted = set()
        for a, b in base_edges:
            sa = (a + shift) % mod
            sb = (b + shift) % mod
            e = (min(sa, sb), max(sa, sb))
            assert e not in shifted, "Duplicate edge within shifted tree"
            assert e not in covered, f"Edge {e} covered by multiple shifted copies"
            shifted.add(e)
            covered.add(e)
        assert len(shifted) == n_edges

    expected_total_edges = mod * (mod - 1) // 2
    assert len(covered) == expected_total_edges, f"Covered {len(covered)} != {expected_total_edges}"


def main() -> None:
    print("=== MATH-10522 Verification: Ringel's Conjecture (Montgomery-Pokrovskiy-Sudakov 2021) ===")
    expected_counts = {1: 1, 2: 1, 3: 2, 4: 3, 5: 6, 6: 11}  # OEIS A000055
    total_verified = 0

    for n_edges, exp_count in expected_counts.items():
        trees = generate_all_trees(n_edges)
        assert len(trees) == exp_count, f"n={n_edges}: got {len(trees)} trees, expected {exp_count}"
        for tree in trees:
            labeling = find_graceful_labeling(n_edges, tree)
            assert labeling is not None, f"Failed to find graceful labeling for tree {tree}"
            verify_ringel_cyclic_decomposition(n_edges, tree, labeling)
            total_verified += 1
        print(
            f"[PASS] n={n_edges} (K_{2*n_edges+1}): verified all {len(trees)} non-isomorphic trees "
            f"(graceful + rainbow ND-copy + exact {2*n_edges+1}-copy edge decomposition)."
        )

    assert total_verified == 24
    print(f"ALL CHECKS PASSED ({total_verified}/24 non-isomorphic trees for n=1..6).")


if __name__ == "__main__":
    main()

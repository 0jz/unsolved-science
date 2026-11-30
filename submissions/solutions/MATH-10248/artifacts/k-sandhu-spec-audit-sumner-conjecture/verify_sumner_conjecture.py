"""Reproducible verification script for MATH-10248 (Sumner's Conjecture).

Independently verifies:
1. Unquantified n=1 loophole: for n=1, 2n-2 = 0 vertices, so the unique 0-vertex tournament
   cannot contain the 1-vertex oriented tree; hence n >= 2 is a mandatory hypothesis.
2. Exact sharpness of 2n - 2 for all n in 2..20: the regular tournament T_{2n-3} on 2n - 3
   vertices has uniform out-degree n - 2 < n - 1, so it cannot contain the n-vertex out-star
   K_{1, n-1}^+.
3. Exhaustive verification of Sumner's conjecture for n = 2, 3, 4 (all labeled tournaments on
   2n - 2 in {2, 4, 6} vertices contain every non-isomorphic oriented tree on n vertices).
"""

from __future__ import annotations


def verify_n1_loophole() -> None:
    n = 1
    tournament_order = 2 * n - 2
    assert tournament_order == 0 < n
    print("[PASS] Unquantified n=1 loophole verified: 2(1)-2 = 0 vertices cannot contain a 1-vertex tree.")


def verify_regular_tournament_sharpness() -> None:
    """Verify T_{2n-3} is a valid (2n-3)-vertex tournament with max out-degree n-2 < n-1."""
    for n in range(2, 21):
        m = 2 * n - 3
        out_deg = [0] * m
        for i in range(m):
            for j in range(m):
                if i == j:
                    continue
                diff = (j - i) % m
                arc_ij = 1 <= diff <= n - 2
                arc_ji = 1 <= ((i - j) % m) <= n - 2
                assert arc_ij != arc_ji, f"Not a tournament at n={n}, ({i},{j})"
                if arc_ij:
                    out_deg[i] += 1
        assert all(d == n - 2 for d in out_deg), f"Unexpected out-degrees for T_{m}"
        assert max(out_deg) < n - 1  # Out-star K_{1, n-1}^+ requires a vertex of out-degree >= n-1
    print("[PASS] Sharpness of 2n-2 verified for n=2..20: regular T_{2n-3} has max out-deg n-2 < n-1 (omits out-star).")


def contains_oriented_tree(m: int, out_mask: list[int], tree_arcs: list[tuple[int, int]], k: int) -> bool:
    """Backtracking check whether tournament on m vertices (given by out_mask) contains oriented tree on k verts."""
    # Precompute constraints for each tree vertex v relative to already-placed vertices < v
    req_out_from: list[list[int]] = [[] for _ in range(k)]  # u < v with u -> v
    req_in_to: list[list[int]] = [[] for _ in range(k)]     # u < v with v -> u
    for u, v in tree_arcs:
        if u < v:
            req_out_from[v].append(u)
        else:
            req_in_to[u].append(v)

    all_verts = (1 << m) - 1
    img = [-1] * k

    def dfs(idx: int, used: int) -> bool:
        if idx == k:
            return True
        cand = all_verts ^ used
        for u in req_out_from[idx]:
            cand &= out_mask[img[u]]
        for u in req_in_to[idx]:
            # Need w -> img[u], i.e., img[u] not in out_mask[w]; equivalently w not in out_mask[img[u]]
            cand &= all_verts ^ out_mask[img[u]]
        while cand:
            lsb = cand & -cand
            w = lsb.bit_length() - 1
            img[idx] = w
            if dfs(idx + 1, used | lsb):
                return True
            cand ^= lsb
        return False

    return dfs(0, 0)


def verify_exhaustive_small_n() -> None:
    # n = 2: m = 2, 1 oriented tree (0 -> 1)
    trees_n2 = [[(0, 1)]]
    # n = 3: m = 4, all 3 non-isomorphic oriented trees on 3 vertices
    trees_n3 = [
        [(0, 1), (1, 2)],  # directed path P_3
        [(0, 1), (0, 2)],  # out-star K_{1,2}^+
        [(1, 0), (2, 0)],  # in-star K_{1,2}^-
    ]
    # n = 4: m = 6, all 8 non-isomorphic oriented trees on 4 vertices
    # (4 orientations of star K_{1,3} + 4 orientations of path P_4 up to reversal)
    trees_n4 = [
        [(0, 1), (0, 2), (0, 3)],  # star (3 out, 0 in)
        [(0, 1), (0, 2), (3, 0)],  # star (2 out, 1 in)
        [(0, 1), (2, 0), (3, 0)],  # star (1 out, 2 in)
        [(1, 0), (2, 0), (3, 0)],  # star (0 out, 3 in)
        [(0, 1), (1, 2), (2, 3)],  # path >>>
        [(0, 1), (1, 2), (3, 2)],  # path >>< (sink of in-deg 2)
        [(0, 1), (2, 1), (2, 3)],  # path ><> (alternating)
        [(1, 0), (1, 2), (2, 3)],  # path <>> (source of out-deg 2)
    ]

    # Verify pairwise non-isomorphism of all listed oriented trees for each n
    import itertools

    def canonical_digraph(k: int, arcs: list[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
        return min(
            tuple(sorted((perm[u], perm[v]) for u, v in arcs))
            for perm in itertools.permutations(range(k))
        )

    for k, trees in [(2, trees_n2), (3, trees_n3), (4, trees_n4)]:
        canons = {canonical_digraph(k, arcs) for arcs in trees}
        assert len(canons) == len(trees), f"Duplicate isomorphic oriented trees at n={k}"

    for n, trees in [(2, trees_n2), (3, trees_n3), (4, trees_n4)]:
        m = 2 * n - 2
        pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
        num_tournaments = 1 << len(pairs)
        for bits in range(num_tournaments):
            out_mask = [0] * m
            for idx, (i, j) in enumerate(pairs):
                if (bits >> idx) & 1:
                    out_mask[i] |= 1 << j
                else:
                    out_mask[j] |= 1 << i
            for t_idx, arcs in enumerate(trees):
                assert contains_oriented_tree(m, out_mask, arcs, n), (
                    f"Counterexample at n={n}, m={m}, bits={bits}, tree={t_idx}"
                )
        print(
            f"[PASS] Exhaustive Sumner check n={n} (2n-2={m}): "
            f"all {num_tournaments} labeled tournaments contain all {len(trees)} oriented trees."
        )


def main() -> None:
    print("=== MATH-10248 Verification: Sumner's Universal Tournament Conjecture ===")
    verify_n1_loophole()
    verify_regular_tournament_sharpness()
    verify_exhaustive_small_n()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

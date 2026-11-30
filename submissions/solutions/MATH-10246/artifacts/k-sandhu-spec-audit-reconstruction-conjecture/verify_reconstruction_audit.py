r"""Independent exact combinatorial verification for MATH-10246 (Reconstruction conjecture).

Audits the catalog entry MATH-10246 against primary literature:
  - P. J. Kelly (1957), "A congruence theorem for trees", Pacific J. Math. 7(1):961-968.
  - J. A. Bondy and R. L. Hemminger, "Graph reconstruction - a survey",
    Journal of Graph Theory 1(3):227-268 (1977), DOI: 10.1002/jgt.3190010306.
  - P. K. Stockmeyer, "The falsity of the reconstruction conjecture for tournaments",
    Journal of Graph Theory 1(1):19-25 (1977), DOI: 10.1002/jgt.3190010108
    (disproves the original digraph/tournament reconstruction conjecture for infinitely many n).

Performs 100% exact finite graph & digraph isomorphism verification:
  1. Verifies the |V(G)| >= 3 loophole: for n = 2, K_2 and empty graph E_2 are
     non-isomorphic yet have the identical vertex-deleted deck {K_1, K_1}.
  2. Verifies Kelly's Lemma (exact reconstruction of |E(G)| and degree sequence from
     the vertex-deleted deck) and exhaustive uniqueness of vertex-deleted decks across
     ALL non-isomorphic undirected graphs on n = 3 (4), n = 4 (11), and n = 5 (34) vertices.
  3. Exhibits the exact n = 4 tournament non-reconstructibility counterexample:
     the two non-isomorphic 4-vertex tournaments with score sequences (0,2,2,2) and
     (1,1,1,3) have the IDENTICAL vertex-deleted deck (1 cyclic 3-tournament + 3
     transitive 3-tournaments), illustrating why the original digraph reconstruction
     conjecture is FALSE (Stockmeyer 1977) and must not be conflated with Kelly-Ulam.
"""

from __future__ import annotations

import itertools


def canonical_undirected(n: int, edges: frozenset[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    best: tuple[tuple[int, int], ...] | None = None
    for perm in itertools.permutations(range(n)):
        rel = tuple(sorted((min(perm[u], perm[v]), max(perm[u], perm[v])) for u, v in edges))
        if best is None or rel < best:
            best = rel
    assert best is not None
    return best


def undirected_deck(n: int, edges: frozenset[tuple[int, int]]) -> tuple[tuple[tuple[int, int], ...], ...]:
    cards = []
    for v in range(n):
        idx_map = {u: (u if u < v else u - 1) for u in range(n) if u != v}
        sub_edges = frozenset(
            (min(idx_map[a], idx_map[b]), max(idx_map[a], idx_map[b]))
            for a, b in edges
            if a != v and b != v
        )
        cards.append(canonical_undirected(n - 1, sub_edges))
    return tuple(sorted(cards))


def canonical_digraph(n: int, arcs: frozenset[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    best: tuple[tuple[int, int], ...] | None = None
    for perm in itertools.permutations(range(n)):
        rel = tuple(sorted((perm[u], perm[v]) for u, v in arcs))
        if best is None or rel < best:
            best = rel
    assert best is not None
    return best


def digraph_deck(n: int, arcs: frozenset[tuple[int, int]]) -> tuple[tuple[tuple[int, int], ...], ...]:
    cards = []
    for v in range(n):
        idx_map = {u: (u if u < v else u - 1) for u in range(n) if u != v}
        sub_arcs = frozenset((idx_map[a], idx_map[b]) for a, b in arcs if a != v and b != v)
        cards.append(canonical_digraph(n - 1, sub_arcs))
    return tuple(sorted(cards))


def main() -> None:
    # 1. Exact n = 2 loophole: K_2 vs empty graph E_2
    k2 = frozenset({(0, 1)})
    e2: frozenset[tuple[int, int]] = frozenset()
    assert canonical_undirected(2, k2) != canonical_undirected(2, e2)
    assert undirected_deck(2, k2) == undirected_deck(2, e2)
    print("[PASS] Loophole n=2: K_2 != E_2 are non-isomorphic yet have identical deck {K_1, K_1} (requires n >= 3)")

    # 2. Exhaustive undirected reconstruction + Kelly's Lemma for n = 3, 4, 5
    expected_counts = {3: 4, 4: 11, 5: 34}
    for n, exp_iso in expected_counts.items():
        all_pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        iso_reps: dict[tuple[tuple[int, int], ...], frozenset[tuple[int, int]]] = {}
        for mask in range(1 << len(all_pairs)):
            edges = frozenset(all_pairs[i] for i in range(len(all_pairs)) if (mask >> i) & 1)
            can = canonical_undirected(n, edges)
            if can not in iso_reps:
                iso_reps[can] = edges
        assert len(iso_reps) == exp_iso

        decks = {}
        for can, edges in iso_reps.items():
            deck = undirected_deck(n, edges)
            # Verify Kelly's Lemma: |E(G)| = sum(|E(G - v)|) / (n - 2)
            sum_card_edges = sum(len(card) for card in deck)
            assert sum_card_edges % (n - 2) == 0
            rec_e = sum_card_edges // (n - 2)
            assert rec_e == len(edges)
            # Reconstruct degree sequence from deck
            rec_degs = sorted(rec_e - len(card) for card in deck)
            true_degs = sorted(sum(1 for a, b in edges if a == v or b == v) for v in range(n))
            assert rec_degs == true_degs
            assert deck not in decks, f"Non-reconstructible pair at n={n}!"
            decks[deck] = can
        print(f"[PASS] Exhaustive n={n}: all {exp_iso} non-isomorphic undirected graphs have unique decks & satisfy Kelly's Lemma")

    # 3. Exact n = 4 tournament non-reconstructibility counterexample (Stockmeyer small-order phenomenon)
    # T1: 3-cycle (0->1->2->0) beating sink 3 (scores 0, 2, 2, 2)
    t1 = frozenset({(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)})
    # T2: source 3 beating 3-cycle (0->1->2->0) (scores 1, 1, 1, 3)
    t2 = frozenset({(0, 1), (1, 2), (2, 0), (3, 0), (3, 1), (3, 2)})
    assert canonical_digraph(4, t1) != canonical_digraph(4, t2)
    d1 = digraph_deck(4, t1)
    d2 = digraph_deck(4, t2)
    assert d1 == d2
    print("[PASS] Digraph counterexample (n=4 tournaments): T_{(0,2,2,2)} != T_{(1,1,1,3)} share identical vertex-deleted deck")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

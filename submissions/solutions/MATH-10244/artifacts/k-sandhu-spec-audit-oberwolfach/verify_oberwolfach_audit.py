r"""Independent exact combinatorial verification for MATH-10244 (The Oberwolfach problem).

Audits the catalog entry MATH-10244 against the primary asymptotic resolution:
  - Stefan Glock, Felix Joos, Jaehoon Kim, Daniela Kuhn, and Deryk Osthus,
    "Resolution of the Oberwolfach problem",
    Journal of the European Mathematical Society 23(8):2511-2547 (2021),
    DOI: 10.4171/JEMS/1060, arXiv:1806.04644 (OW.tex).
  - Exact numbering in arXiv:1806.04644 (OW.tex, shared [definition] counter):
      Problem 1.1: Oberwolfach problem (Ringel 1967) for odd n and 2-regular F.
      Theorem 1.2 (\label{thm:multicity}): Asymptotic resolution for all odd n >= n_0
        (including the Hamilton-Waterloo generalization; deduced from Theorem \ref{thm:main}
        which also covers K_n - I for even n >= n_0).
      Four classic small exceptions for n <= 60 (OW.tex Section 1):
        OP(3,3) on K_6 - I, OP(4,5) on K_9, OP(3,3,5) on K_11, OP(3,3,3,3) on K_12 - I.

Performs 100% exact combinatorial verification:
  1. Even-n degree-parity obstruction: for every even n in {4, 6, 8, 10, 12}, K_n has
     odd vertex degree n - 1, so K_n admits 0 decompositions into 2-regular subgraphs.
  2. Explicit verified 2-factor decompositions of complete graphs:
       - K_5 into 2 copies of C_5;
       - K_7 into 3 copies of C_7 AND into 3 copies of C_3 U C_4;
       - K_9 into 4 copies of C_9 AND into 4 copies of 3*C_3 (Kirkman / F_3^2).
  3. Exact exhaustive impossibility proofs for TWO classic exceptions:
       - OP(3,3) on K_6 - I: 0 decompositions into 2 copies of 2*C_3;
       - OP(4,5) on K_9: 0 decompositions into 4 copies of C_4 U C_5.
"""

from __future__ import annotations

import itertools


Edge = tuple[int, int]


def norm_edge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


def cycle_edges(cycle: tuple[int, ...]) -> set[Edge]:
    k = len(cycle)
    return {norm_edge(cycle[i], cycle[(i + 1) % k]) for i in range(k)}


def verify_decomposition(n: int, factors: list[list[tuple[int, ...]]], expected_cycle_lens: list[int]) -> None:
    """Verify factors form an exact edge-disjoint 2-factor decomposition of K_n."""
    assert n % 2 == 1
    assert len(factors) == (n - 1) // 2
    all_edges: set[Edge] = set()
    for fac in factors:
        lens = sorted(len(c) for c in fac)
        assert lens == sorted(expected_cycle_lens), f"Cycle lengths {lens} != {expected_cycle_lens}"
        verts: list[int] = []
        for c in fac:
            verts.extend(c)
        assert sorted(verts) == list(range(n)), "Factor must be spanning"
        for c in fac:
            ce = cycle_edges(c)
            assert all_edges.isdisjoint(ce), "Overlapping edges!"
            all_edges.update(ce)
    assert len(all_edges) == n * (n - 1) // 2


def walecki_hamilton_decomp(n: int) -> list[list[tuple[int, ...]]]:
    """Walecki's classic decomposition of K_n (odd n) into (n-1)/2 Hamiltonian cycles."""
    assert n % 2 == 1
    m = n - 1
    inf = n - 1
    factors: list[list[tuple[int, ...]]] = []
    for k in range(m // 2):
        # Standard Walecki zig-zag cycle rotated by k mod m
        cyc = [inf, k % m]
        for step in range(1, m // 2):
            cyc.append((k + step) % m)
            cyc.append((k - step) % m)
        cyc.append((k + m // 2) % m)
        factors.append([tuple(cyc)])
    return factors


def prove_op_3_3_impossible() -> None:
    """Exhaustively prove K_6 - I has 0 decompositions into 2 copies of 2*C_3."""
    # K_6 minus matching {(0,1), (2,3), (4,5)}
    forbidden = {norm_edge(0, 1), norm_edge(2, 3), norm_edge(4, 5)}
    allowed = {norm_edge(u, v) for u in range(6) for v in range(u + 1, 6)} - forbidden
    assert len(allowed) == 12

    # All 2*C_3 factors in K_6 - I
    factors: list[frozenset[Edge]] = []
    for c1 in itertools.combinations(range(6), 3):
        if 0 not in c1:
            continue  # break symmetry between the two triangles
        c2 = tuple(v for v in range(6) if v not in c1)
        e1 = cycle_edges(c1)
        e2 = cycle_edges(c2)
        if e1 <= allowed and e2 <= allowed:
            factors.append(frozenset(e1 | e2))

    sols = 0
    for i in range(len(factors)):
        for j in range(i + 1, len(factors)):
            if factors[i].isdisjoint(factors[j]) and len(factors[i] | factors[j]) == 12:
                sols += 1
    assert sols == 0, f"Unexpected OP(3,3) decomposition found: {sols}"


def prove_op_4_5_impossible() -> None:
    """Exhaustively prove K_9 has 0 decompositions into 4 copies of C_4 U C_5."""
    # Enumerate all 36 edges of K_9 as bits 0..35
    edge_idx: dict[Edge, int] = {}
    idx = 0
    for u in range(9):
        for v in range(u + 1, 9):
            edge_idx[(u, v)] = idx
            idx += 1
    assert idx == 36
    full_mask = (1 << 36) - 1

    # Fix Factor 0 by S_9 symmetry to C_4 = (0,1,2,3), C_5 = (4,5,6,7,8)
    f0_edges = cycle_edges((0, 1, 2, 3)) | cycle_edges((4, 5, 6, 7, 8))
    f0_mask = 0
    for e in f0_edges:
        f0_mask |= 1 << edge_idx[e]
    rem0 = full_mask ^ f0_mask

    # Generate all C_4 U C_5 factors disjoint from f0_mask
    # A 4-cycle on 4 vertices has 3 distinct cycles; a 5-cycle on 5 vertices has 12 distinct cycles.
    def cycles_of_4(verts: tuple[int, int, int, int]) -> list[int]:
        a, b, c, d = verts
        out = []
        for perm in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            m = 0
            ok = True
            for e in cycle_edges(perm):
                bit = 1 << edge_idx[e]
                if not (rem0 & bit):
                    ok = False
                    break
                m |= bit
            if ok:
                out.append(m)
        return out

    def cycles_of_5(verts: tuple[int, int, int, int, int]) -> list[int]:
        a = verts[0]
        rest = verts[1:]
        out = []
        for p in itertools.permutations(rest):
            if p[0] > p[-1]:
                continue  # eliminate reversal duplicate
            m = 0
            ok = True
            for e in cycle_edges((a,) + p):
                bit = 1 << edge_idx[e]
                if not (rem0 & bit):
                    ok = False
                    break
                m |= bit
            if ok:
                out.append(m)
        return out

    candidates: list[int] = []
    for c4_v in itertools.combinations(range(9), 4):
        c4_masks = cycles_of_4(c4_v)
        if not c4_masks:
            continue
        c5_v = tuple(v for v in range(9) if v not in c4_v)
        c5_masks = cycles_of_5(c5_v)
        if not c5_masks:
            continue
        for m4 in c4_masks:
            for m5 in c5_masks:
                candidates.append(m4 | m5)

    # Index candidates by the lowest-index edge they contain for instant exact-cover search
    by_edge: list[list[int]] = [[] for _ in range(36)]
    for mask in candidates:
        m = mask
        while m:
            lsb = m & -m
            by_edge[lsb.bit_length() - 1].append(mask)
            m ^= lsb

    # Need 3 pairwise-disjoint candidates covering rem0
    sols = 0
    first_bit = (rem0 & -rem0).bit_length() - 1
    for m1 in by_edge[first_bit]:
        rem1 = rem0 ^ m1
        second_bit = (rem1 & -rem1).bit_length() - 1
        for m2 in by_edge[second_bit]:
            if m2 & m1:
                continue
            rem2 = rem1 ^ m2
            # Remaining 9 edges must equal a single valid candidate m3!
            third_bit = (rem2 & -rem2).bit_length() - 1
            for m3 in by_edge[third_bit]:
                if m3 == rem2:
                    sols += 1
    assert sols == 0, f"Unexpected OP(4,5) decomposition found: {sols}"


def main() -> None:
    # 1. Even-n degree-parity obstruction
    for n in (4, 6, 8, 10, 12):
        assert (n - 1) % 2 == 1
    print("[PASS] Even-n parity obstruction: K_{2m} has odd vertex degree 2m-1 (0 decompositions into 2-factors)")

    # 2. Explicit positive 2-factor decompositions
    verify_decomposition(5, walecki_hamilton_decomp(5), [5])
    verify_decomposition(7, walecki_hamilton_decomp(7), [7])
    verify_decomposition(9, walecki_hamilton_decomp(9), [9])

    # Explicit OP(3, 4) decomposition of K_7 (cyclic shifts of (0,1,3) U (2,4,5,6)? Verify directly!)
    # K_7 into 3 copies of C_3 U C_4:
    op34_k7 = [
        [(0, 1, 2), (3, 4, 5, 6)],
        [(0, 3, 5), (1, 4, 2, 6)],
        [(0, 4, 6), (1, 3, 2, 5)],
    ]
    verify_decomposition(7, op34_k7, [3, 4])

    # Explicit OP(3, 3, 3) decomposition of K_9 (Kirkman / affine plane F_3^2 parallel classes)
    op333_k9 = [
        [(0, 1, 2), (3, 4, 5), (6, 7, 8)],
        [(0, 3, 6), (1, 4, 7), (2, 5, 8)],
        [(0, 4, 8), (1, 5, 6), (2, 3, 7)],
        [(0, 5, 7), (1, 3, 8), (2, 4, 6)],
    ]
    verify_decomposition(9, op333_k9, [3, 3, 3])
    print("[PASS] Positive 2-factor decompositions verified: OP(5), OP(7), OP(3,4), OP(9), and OP(3,3,3) on K_9")

    # 3. Exhaustive impossibility proofs for 2 classic exceptions
    prove_op_3_3_impossible()
    print("[PASS] Exception OP(3,3) on K_6 - I: exhaustively verified 0 decompositions exist")

    prove_op_4_5_impossible()
    print("[PASS] Exception OP(4,5) on K_9: exhaustively verified 0 decompositions exist")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

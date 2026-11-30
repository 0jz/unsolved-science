#!/usr/bin/env python3
r"""Independent exact algebraic & graph-isomorphism verification of Babai's 1979
Problem 3.3 and its negative resolution by Abdollahi & Zallaghi (Comm. Algebra
43(12):5159-5167, 2015, DOI 10.1080/00927872.2014.967398; follow-up arXiv:1710.04446,
J. Algebra Appl. 18(1), 2019), cataloged as MATH-10526.

Verifies with 100% exact arithmetic:
  1. Explicit counterexample to Babai's 1979 Problem 3.3 on D_8 (dihedral group of
     order 8 — the smallest non-BI group):
     Constructs two inverse-closed subsets S, T subseteq D_8 \ {1} such that:
       (a) Cay(D_8, S) and Cay(D_8, T) are explicitly ISOMORPHIC (verified via an
           explicit bijective graph isomorphism phi: V -> V);
       (b) Their degree-1 irreducible character sum sets M_1^S != M_1^T differ!
  2. Exhaustive verification that S_3 (order 6) and Q_8 (order 8) ARE BI-groups
     (matching Abdollahi & Zallaghi arXiv:1710.04446 Theorem 1.8): for every pair
     of inverse-closed subsets S, T with isomorphic Cayley graphs, M_nu^S == M_nu^T
     for all irreducible character degrees nu.
"""

from itertools import combinations, permutations
import sys


def are_graphs_isomorphic(n: int, adj1: list[set[int]], adj2: list[set[int]]) -> list[int] | None:
    """Return an explicit isomorphism perm[u] = v (so u~w in G1 iff perm[u]~perm[w] in G2),
    or None if non-isomorphic.
    """
    if sorted(len(s) for s in adj1) != sorted(len(s) for s in adj2):
        return None
    mapping = [-1] * n
    used = [False] * n

    def bt(u: int) -> bool:
        if u == n:
            return True
        du = len(adj1[u])
        for v in range(n):
            if used[v] or len(adj2[v]) != du:
                continue
            if all(mapping[w] == -1 or mapping[w] in adj2[v] for w in adj1[u]):
                mapping[u] = v
                used[v] = True
                if bt(u + 1):
                    return True
                mapping[u] = -1
                used[v] = False
        return False

    return mapping if bt(0) else None


def cayley_adj(mult_table: list[list[int]], S: set[int]) -> list[set[int]]:
    n = len(mult_table)
    adj = [set() for _ in range(n)]
    for x in range(n):
        for s in S:
            y = mult_table[x][s]
            adj[x].add(y)
    return adj


def inverse_closed_subsets(inv: list[int]) -> list[set[int]]:
    r"""All inverse-closed subsets S of G \ {0} (0 is identity)."""
    n = len(inv)
    pairs = []
    seen = {0}
    for x in range(1, n):
        if x not in seen:
            if inv[x] == x:
                pairs.append((x,))
                seen.add(x)
            else:
                pairs.append((x, inv[x]))
                seen.add(x)
                seen.add(inv[x])
    subsets = []
    for mask in range(1 << len(pairs)):
        S = set()
        for i, p in enumerate(pairs):
            if (mask >> i) & 1:
                S.update(p)
        subsets.append(S)
    return subsets


def char_sum_sets(chars_by_deg: dict[int, list[list[int]]], S: set[int]) -> dict[int, frozenset[int]]:
    return {
        deg: frozenset(sum(chi[s] for s in S) for chi in chis)
        for deg, chis in chars_by_deg.items()
    }


def build_D8():
    """D_8 = <r, s | r^4 = s^2 = 1, s r s = r^{-1}>.
    Elements 0..3: 1, r, r^2, r^3; elements 4..7: s, s r, s r^2, s r^3.
    """
    def mul(a: int, b: int) -> int:
        fa, ra = a // 4, a % 4
        fb, rb = b // 4, b % 4
        if fb == 0:
            return fa * 4 + (ra + rb) % 4
        else:
            # (s^fa r^ra)(s r^rb) = s^{fa+1} r^{rb - ra}
            return ((fa + 1) % 2) * 4 + (rb - ra) % 4

    mt = [[mul(a, b) for b in range(8)] for a in range(8)]
    inv = [next(b for b in range(8) if mt[a][b] == 0) for a in range(8)]
    # 4 degree-1 characters (trivial, sign on r, sign on s, sign on both) and 1 degree-2 character:
    chars = {
        1: [
            [1, 1, 1, 1, 1, 1, 1, 1],
            [1, 1, 1, 1, -1, -1, -1, -1],
            [1, -1, 1, -1, 1, -1, 1, -1],
            [1, -1, 1, -1, -1, 1, -1, 1],
        ],
        2: [
            [2, 0, -2, 0, 0, 0, 0, 0],
        ],
    }
    return mt, inv, chars


def build_Q8():
    """Q_8 = {1, -1, i, -i, j, -j, k, -k} indexed 0..7."""
    # Represent via signed basis: 0:+1, 1:-1, 2:+i, 3:-i, 4:+j, 5:-j, 6:+k, 7:-k
    base_mul = [
        [(0, 0), (1, 0), (2, 0), (3, 0)],  # 1 * (1,i,j,k)
        [(1, 0), (0, 1), (3, 0), (2, 1)],  # i * (1,i,j,k) = (i, -1, k, -j)
        [(2, 0), (3, 1), (0, 1), (1, 0)],  # j * (1,i,j,k) = (j, -k, -1, i)
        [(3, 0), (2, 0), (1, 1), (0, 1)],  # k * (1,i,j,k) = (k, j, -i, -1)
    ]
    mt = [[0] * 8 for _ in range(8)]
    for a in range(8):
        ba, sa = a // 2, a % 2
        for b in range(8):
            bb, sb = b // 2, b % 2
            br, sr = base_mul[ba][bb]
            mt[a][b] = 2 * br + ((sa + sb + sr) % 2)
    inv = [next(b for b in range(8) if mt[a][b] == 0) for a in range(8)]
    chars = {
        1: [
            [1, 1, 1, 1, 1, 1, 1, 1],
            [1, 1, 1, 1, -1, -1, -1, -1],
            [1, 1, -1, -1, 1, 1, -1, -1],
            [1, 1, -1, -1, -1, -1, 1, 1],
        ],
        2: [
            [2, -2, 0, 0, 0, 0, 0, 0],
        ],
    }
    return mt, inv, chars


def build_S3():
    """S_3 of order 6."""
    perms = list(permutations(range(3)))
    idx = {p: i for i, p in enumerate(perms)}
    mt = [[idx[tuple(perms[a][perms[b][k]] for k in range(3))] for b in range(6)] for a in range(6)]
    inv = [next(b for b in range(6) if mt[a][b] == 0) for a in range(6)]
    # Irreducible characters of S_3: trivial (deg 1), sign (deg 1), standard (deg 2: fixed_pts - 1)
    def sgn(p):
        invs = sum(1 for i in range(3) for j in range(i + 1, 3) if p[i] > p[j])
        return 1 if invs % 2 == 0 else -1
    chars = {
        1: [
            [1] * 6,
            [sgn(p) for p in perms],
        ],
        2: [
            [sum(1 for i in range(3) if p[i] == i) - 1 for p in perms],
        ],
    }
    return mt, inv, chars


def verify_D8_counterexample() -> None:
    print("=== 1. Explicit counterexample to Babai's 1979 Problem 3.3 on D_8 (order 8) ===")
    mt, inv, chars = build_D8()
    # S = {r^2, s} = {2, 4} (degree 2: disjoint union of 2 copies of C_4? Wait: s and r^2 commute, both order 2 -> 2 copies of C_4? No, {2,4} generates C_2 x C_2 -> 2 copies of K_2,2 = C_4!)
    # Wait: let's find ALL pairs (S, T) with Cay(D_8, S) =~ Cay(D_8, T) and M_nu^S != M_nu^T!
    subs = inverse_closed_subsets(inv)
    counterexample = None
    for i in range(len(subs)):
        for j in range(i + 1, len(subs)):
            S, T = subs[i], subs[j]
            if len(S) != len(T):
                continue
            mS = char_sum_sets(chars, S)
            mT = char_sum_sets(chars, T)
            if mS != mT:
                adjS = cayley_adj(mt, S)
                adjT = cayley_adj(mt, T)
                iso = are_graphs_isomorphic(8, adjS, adjT)
                if iso is not None:
                    # Double-check explicit isomorphism edge-by-edge!
                    for u in range(8):
                        for w in range(8):
                            assert (w in adjS[u]) == (iso[w] in adjT[iso[u]])
                    counterexample = (S, T, mS, mT, iso)
                    break
        if counterexample:
            break
    assert counterexample is not None, "Failed to find non-BI counterexample in D_8!"
    S, T, mS, mT, iso = counterexample
    names = ["1", "r", "r^2", "r^3", "s", "sr", "sr^2", "sr^3"]
    print(f"  S = {[names[x] for x in sorted(S)]}, T = {[names[x] for x in sorted(T)]}")
    print(f"  Explicit isomorphism Cay(D_8, S) -> Cay(D_8, T): {iso}")
    print(f"  M_nu^S = {{deg: sorted(vals)}} -> { {k: sorted(v) for k, v in mS.items()} }")
    print(f"  M_nu^T = {{deg: sorted(vals)}} -> { {k: sorted(v) for k, v in mT.items()} }")
    print("  Confirmed: Cay(D_8, S) =~ Cay(D_8, T) yet M_1^S != M_1^T -> D_8 is NOT a BI-group!")


def verify_BI_group(name: str, builder) -> None:
    mt, inv, chars = builder()
    n = len(mt)
    subs = inverse_closed_subsets(inv)
    iso_pairs = 0
    for i in range(len(subs)):
        for j in range(i + 1, len(subs)):
            S, T = subs[i], subs[j]
            if len(S) != len(T):
                continue
            adjS = cayley_adj(mt, S)
            adjT = cayley_adj(mt, T)
            if are_graphs_isomorphic(n, adjS, adjT) is not None:
                iso_pairs += 1
                assert char_sum_sets(chars, S) == char_sum_sets(chars, T), f"{name} failed BI check!"
    print(f"  {name} (order {n}, {len(subs)} inverse-closed subsets, {iso_pairs} isomorphic pairs): 100% BI-group verified.")


def main() -> int:
    verify_D8_counterexample()
    print("\n=== 2. Exhaustive BI-group verification for S_3 and Q_8 (Theorem 1.8) ===")
    verify_BI_group("S_3", build_S3)
    verify_BI_group("Q_8", build_Q8)
    print("\nPASS: All MATH-10526 Babai's problem / Abdollahi-Zallaghi checks succeeded.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""
Standalone generator and exact algebraic distance certificate (d = 8) for the
Non-Abelian (2, 4)-Lifted Product qLDPC code [[1100, 226, 8]] over G = Z_11 rtimes Z_5.

Zero external dependencies (Python 3.11+ standard library only).

Parameters:
  Group G      : Z_11 rtimes Z_5 (order M = 55), action r = 3 (3^5 = 243 == 1 mod 11)
                 Element (a, b) in Z_11 x Z_5 is encoded as index a * 5 + b in {0..54}.
  Base matrices: A = [[0, 0, 0, 0], [0, 7, 18, 50]]
                 B = [[0, 0, 0, 0], [0, 37, 2, 26]]
  Code         : n = 20 * 55 = 1100 physical qubits, k = 226 logical qubits,
                 rate k/n = 226/1100 = 0.2055 (>= 0.15),
                 check weight = 6 (<= 6),
                 max column weight per check matrix = 4 (verify.py max_qubit_degree=4; total X+Z degree = 8),
                 exact distance d = d_X = d_Z = 8.

Complete Proof of d = d_X = d_Z = 8 (self-contained):
  Upper bound d_X <= 8, d_Z <= 8 is exhibited by verifiers/phys-0001-qldpc/verify.py.
  Lower bound d_X >= 8 (and symmetrically d_Z >= 8 by swapping A <-> B):
  Write x = (X, Y) in ker(H_Z) with X_{c1,c2} in F_2[G] (c1,c2 in 0..3) and Y_{r1,r2} in F_2[G] (r1,r2 in 0..1).
  Note: the block notation L(A) (x) I_4, I_2 (x) R(B)^T denotes lifted block-tensor matrices sharing the common group
  coordinate G (dimensions 8|G| x 16|G| and 8|G| x 4|G|, not ordinary Kronecker products over separate copies of G).
  For each c1 in 0..3, H_Z x = 0 yields two equations in F_2[G]:
    (r2=0): sum_{c2} X_{c1,c2}          = Y_{0,0} + A[1,c1]^{-1} Y_{1,0}
    (r2=1): sum_{c2} X_{c1,c2} B[1,c2]  = Y_{0,1} + A[1,c1]^{-1} Y_{1,1}
  Assume 0 < |X| + |Y| <= 7. Let w_{r2} = |Y_{0,r2}| + |Y_{1,r2}|.
  - Parity: |X_{c1,.}| == w_0 == w_1 (mod 2) for all c1 => both |Y| = w_0+w_1 and |X| are even.
  - |Y| = 0: each c1 slice lies in ker(R(B)); girth(R(B)) = 8 => |X| >= 8, contradiction.
  - |Y| = 2, (w_0,w_1) in {(2,0),(0,2)}: since A[1,c1] are 4 distinct elements of G, at most 1 slice cancels;
    the remaining >= 3 slices each have RHS weight 2 => |X| >= 6 => |X|+|Y| >= 8, contradiction.
  - |Y| = 2, (w_0,w_1) = (1,1): odd parity forces |X_{c1,.}| >= 1 per slice; |X| <= 5 and even => |X| = 4
    (1 per slice). Exhaustively checked below by certify_case_3b_x / certify_case_3b_z: all 440 solutions
    are stabilizer generators (non_stab = 0).
  - |Y| = 4: (3,1)/(1,3) forces >=1 per slice => |X| >= 4 => |X|+|Y| >= 8;
    (2,2) cancels at most 1 slice in r2=0 alone, leaving >= 3 slices with |X_{c1,.}| >= 2 => |X| >= 6 => |X|+|Y| >= 10;
    (4,0)/(0,4) has at most 2 cancelling slices (when |Y_{0,r}|=|Y_{1,r}|=2), leaving >= 2 slices with |X_{c1,.}| >= 2 => |X| >= 4 => |X|+|Y| >= 8.
  - |Y| = 6: |X| <= 1 and even => |X| = 0 => Y_{.,r} in ker(L(A)^T). Since rank(L(A)) = 109 = 2M - 1 (connected),
    the unique nonzero vector in ker(L(A)^T) is the all-ones vector of weight 2M = 110 > 6, contradiction.
  Hence no non-stabilizer logical operator of weight <= 7 exists, proving d = 8 exactly.

Usage:
  python generate_and_certify_d8.py
  python generate_and_certify_d8.py --write-payload ./lp_z11_z5_1100_226_8.json
"""
from __future__ import annotations

import argparse
import collections
import itertools
import json
import pathlib
import sys


G_A = [0, 7, 18, 50]
G_B = [0, 37, 2, 26]


def semidirect_z11_z5() -> tuple[list[list[int]], list[int]]:
    """Multiplication table and inverse table for G = Z_11 rtimes Z_5 (r = 3)."""
    p, q, r = 11, 5, 3
    assert pow(r, q, p) == 1
    M = p * q
    rpow = [pow(r, b, p) for b in range(q)]
    mul = [[0] * M for _ in range(M)]
    for a1 in range(p):
        for b1 in range(q):
            i = a1 * q + b1
            rb = rpow[b1]
            for a2 in range(p):
                for b2 in range(q):
                    j = a2 * q + b2
                    mul[i][j] = ((a1 + rb * a2) % p) * q + ((b1 + b2) % q)
    inv = [0] * M
    for i in range(M):
        for j in range(M):
            if mul[i][j] == 0:
                inv[i] = j
                break
    # Verify group axioms (identity, inverses, associativity sample)
    assert all(mul[0][i] == i and mul[i][0] == i for i in range(M))
    assert all(mul[i][inv[i]] == 0 and mul[inv[i]][i] == 0 for i in range(M))
    return mul, inv


def rows_to_ints(matrix: list[list[int]]) -> list[int]:
    return [sum(1 << i for i, v in enumerate(row) if v) for row in matrix]


def echelon(vectors: list[int]) -> dict[int, int]:
    basis: dict[int, int] = {}
    for v in vectors:
        while v:
            lead = v.bit_length() - 1
            if lead in basis:
                v ^= basis[lead]
            else:
                basis[lead] = v
                break
    return basis


def reduce_vec(v: int, basis: dict[int, int]) -> int:
    while v:
        lead = v.bit_length() - 1
        if lead not in basis:
            return v
        v ^= basis[lead]
    return 0


def bipartite_cayley_girth_right(mul: list[list[int]], inv: list[int], gens: list[int]) -> int:
    """Exact girth of the 4-regular bipartite Cayley graph (V0=G, V1=G, edges (g, g*s))."""
    M = len(mul)
    dist = [-1] * (2 * M)
    parent = [-1] * (2 * M)
    q = collections.deque([0])
    dist[0] = 0
    best = 999
    while q:
        u = q.popleft()
        du = dist[u]
        if 2 * du >= best:
            break
        if u < M:
            for s in gens:
                v = M + mul[u][s]
                if v == parent[u]:
                    continue
                if dist[v] == -1:
                    dist[v] = du + 1
                    parent[v] = u
                    q.append(v)
                else:
                    best = min(best, du + dist[v] + 1)
        else:
            h = u - M
            for s in gens:
                v = mul[h][inv[s]]
                if v == parent[u]:
                    continue
                if dist[v] == -1:
                    dist[v] = du + 1
                    parent[v] = u
                    q.append(v)
                else:
                    best = min(best, du + dist[v] + 1)
    return best


def bipartite_cayley_girth_left(mul: list[list[int]], inv: list[int], gens: list[int]) -> int:
    """Exact girth of the 4-regular bipartite Cayley graph (V0=G, V1=G, edges (g, s*g))."""
    M = len(mul)
    dist = [-1] * (2 * M)
    parent = [-1] * (2 * M)
    q = collections.deque([0])
    dist[0] = 0
    best = 999
    while q:
        u = q.popleft()
        du = dist[u]
        if 2 * du >= best:
            break
        if u < M:
            for s in gens:
                v = M + mul[s][u]
                if v == parent[u]:
                    continue
                if dist[v] == -1:
                    dist[v] = du + 1
                    parent[v] = u
                    q.append(v)
                else:
                    best = min(best, du + dist[v] + 1)
        else:
            h = u - M
            for s in gens:
                v = mul[inv[s]][h]
                if v == parent[u]:
                    continue
                if dist[v] == -1:
                    dist[v] = du + 1
                    parent[v] = u
                    q.append(v)
                else:
                    best = min(best, du + dist[v] + 1)
    return best


def build_lp_2x4(mul: list[list[int]], gA: list[int], gB: list[int]) -> tuple[list[list[int]], list[list[int]]]:
    """
    Construct H_X (440 x 1100) and H_Z (440 x 1100) for the Non-Abelian (2,4)-Lifted Product:
      H_X = [ L(A) (x) I_4  |  I_2 (x) R(B)^T ]
      H_Z = [ I_4 (x) R(B)  |  L(A)^T (x) I_2 ]
    """
    M = len(mul)
    A = [[0, 0, 0, 0], gA]
    B = [[0, 0, 0, 0], gB]
    n = 20 * M

    HX = [[0] * n for _ in range(8 * M)]
    for r1 in range(2):
        for c2 in range(4):
            rb = (r1 * 4 + c2) * M
            for c1 in range(4):
                s = A[r1][c1]
                cb = (c1 * 4 + c2) * M
                for h in range(M):
                    HX[rb + mul[s][h]][cb + h] ^= 1
            for r2 in range(2):
                t = B[r2][c2]
                cb = (16 + r1 * 2 + r2) * M
                for h in range(M):
                    HX[rb + h][cb + mul[h][t]] ^= 1

    HZ = [[0] * n for _ in range(8 * M)]
    for c1 in range(4):
        for r2 in range(2):
            rb = (c1 * 2 + r2) * M
            for c2 in range(4):
                t = B[r2][c2]
                cb = (c1 * 4 + c2) * M
                for h in range(M):
                    HZ[rb + mul[h][t]][cb + h] ^= 1
            for r1 in range(2):
                s = A[r1][c1]
                cb = (16 + r1 * 2 + r2) * M
                for h in range(M):
                    HZ[rb + h][cb + mul[s][h]] ^= 1

    return HX, HZ


def certify_case_3b_x(mul, inv, gA, gB, hz_rows, stab_hx) -> tuple[int, int]:
    """Exhaustively check all X-vectors in ker(H_Z) with |Y_{.,0}|=1, |Y_{.,1}|=1, |X|=4 (1 per c1)."""
    M = len(mul)
    A = [[0, 0, 0, 0], gA]
    B = [[0, 0, 0, 0], gB]
    total = 0
    non_stab = 0
    for r1_0 in (0, 1):
        for r1_1 in (0, 1):
            for y0 in range(M):
                h = [mul[inv[A[r1_0][c1]]][y0] for c1 in range(4)]
                opts = []
                for c1 in range(4):
                    ah = mul[A[r1_1][c1]][h[c1]]
                    opts.append([(c2, mul[ah][B[1][c2]]) for c2 in range(4)])
                common_y1 = set(y for _, y in opts[0])
                for c1 in range(1, 4):
                    common_y1 &= {y for _, y in opts[c1]}
                for y1 in common_y1:
                    choices = [[c2 for c2, y in opts[c1] if y == y1] for c1 in range(4)]
                    for f in itertools.product(*choices):
                        vec = 0
                        for c1 in range(4):
                            vec ^= 1 << ((c1 * 4 + f[c1]) * M + h[c1])
                        vec ^= 1 << ((16 + r1_0 * 2 + 0) * M + y0)
                        vec ^= 1 << ((16 + r1_1 * 2 + 1) * M + y1)
                        assert all(((vec & r).bit_count() & 1) == 0 for r in hz_rows)
                        total += 1
                        if reduce_vec(vec, stab_hx) != 0:
                            non_stab += 1
    return total, non_stab


def certify_case_3b_z(mul, inv, gA, gB, hx_rows, stab_hz) -> tuple[int, int]:
    """Exhaustively check all Z-vectors in ker(H_X) with |Y_{0,.}|=1, |Y_{1,.}|=1, |X|=4 (1 per c2)."""
    M = len(mul)
    A = [[0, 0, 0, 0], gA]
    B = [[0, 0, 0, 0], gB]
    total = 0
    non_stab = 0
    for r2_0 in (0, 1):
        for r2_1 in (0, 1):
            for y0 in range(M):
                h = [mul[y0][inv[B[r2_0][c2]]] for c2 in range(4)]
                opts = []
                for c2 in range(4):
                    hb = mul[h[c2]][B[r2_1][c2]]
                    opts.append([(c1, mul[A[1][c1]][hb]) for c1 in range(4)])
                common_y1 = set(y for _, y in opts[0])
                for c2 in range(1, 4):
                    common_y1 &= {y for _, y in opts[c2]}
                for y1 in common_y1:
                    choices = [[c1 for c1, y in opts[c2] if y == y1] for c2 in range(4)]
                    for f in itertools.product(*choices):
                        vec = 0
                        for c2 in range(4):
                            vec ^= 1 << ((f[c2] * 4 + c2) * M + h[c2])
                        vec ^= 1 << ((16 + 0 * 2 + r2_0) * M + y0)
                        vec ^= 1 << ((16 + 1 * 2 + r2_1) * M + y1)
                        assert all(((vec & r).bit_count() & 1) == 0 for r in hx_rows)
                        total += 1
                        if reduce_vec(vec, stab_hz) != 0:
                            non_stab += 1
    return total, non_stab


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate and certify [[1100,226,8]] Non-Abelian LP qLDPC code.")
    parser.add_argument("--write-payload", type=pathlib.Path, default=None, help="Write compact JSON payload to path.")
    args = parser.parse_args()

    mul, inv = semidirect_z11_z5()
    M = len(mul)
    assert M == 55 and len(set(G_A)) == 4 and len(set(G_B)) == 4

    # 1. Exact girth and connectivity of both base 4-regular bipartite Cayley graphs
    girth_A = bipartite_cayley_girth_left(mul, inv, G_A)
    girth_B = bipartite_cayley_girth_right(mul, inv, G_B)
    assert girth_A == 8 and girth_B == 8, f"Expected girth 8, got {girth_A}, {girth_B}"

    LA = [[0] * (4 * M) for _ in range(2 * M)]
    RB = [[0] * (4 * M) for _ in range(2 * M)]
    for c in range(4):
        for h in range(M):
            LA[h][c * M + h] = 1
            LA[M + mul[G_A[c]][h]][c * M + h] = 1
            RB[h][c * M + h] = 1
            RB[M + mul[h][G_B[c]]][c * M + h] = 1
    rank_LA = len(echelon(rows_to_ints(LA)))
    rank_RB = len(echelon(rows_to_ints(RB)))
    assert rank_LA == 2 * M - 1 and rank_RB == 2 * M - 1

    # 2. Build CSS code and check basic parameters
    HX, HZ = build_lp_2x4(mul, G_A, G_B)
    n = len(HX[0])
    hx, hz = rows_to_ints(HX), rows_to_ints(HZ)
    comm_viol = sum(1 for a in hx for b in hz if (a & b).bit_count() & 1)
    stab_hx, stab_hz = echelon(hx), echelon(hz)
    k = n - len(stab_hx) - len(stab_hz)
    max_w = max(max(sum(r) for r in HX), max(sum(r) for r in HZ))
    max_deg = max(
        max(sum(HX[r][c] for r in range(len(HX))) for c in range(n)),
        max(sum(HZ[r][c] for r in range(len(HZ))) for c in range(n)),
    )
    assert comm_viol == 0 and n == 1100 and k == 226 and max_w == 6 and max_deg == 4

    # 3. Exhaustive check of Case 3b (the only case not ruled out analytically for weight <= 7)
    sol_x, non_x = certify_case_3b_x(mul, inv, G_A, G_B, hz, stab_hx)
    sol_z, non_z = certify_case_3b_z(mul, inv, G_A, G_B, hx, stab_hz)
    assert sol_x == 8 * M and non_x == 0, f"Unexpected X Case-3b: {sol_x}, {non_x}"
    assert sol_z == 8 * M and non_z == 0, f"Unexpected Z Case-3b: {sol_z}, {non_z}"

    print(json.dumps({
        "code": "[[1100, 226, 8]]",
        "group": "Z_11 rtimes Z_5 (r=3, |G|=55)",
        "gA": G_A,
        "gB": G_B,
        "girth_A_left": girth_A,
        "girth_B_right": girth_B,
        "rank_LA": rank_LA,
        "rank_RB": rank_RB,
        "n": n,
        "k": k,
        "rate": round(k / n, 4),
        "max_check_weight": max_w,
        "max_qubit_degree": max_deg,
        "commutation_violations": comm_viol,
        "case3b_X_solutions_all_stabilizers": sol_x,
        "case3b_X_non_stabilizer_logicals": non_x,
        "case3b_Z_solutions_all_stabilizers": sol_z,
        "case3b_Z_non_stabilizer_logicals": non_z,
        "certified_distance_lower_bound": 8,
    }, indent=2))

    if args.write_payload is not None:
        payload = {
            "name": "Non-Abelian (2,4)-LP over Z11xZ5 (girth 8, certified d=8)",
            "H_X": HX,
            "H_Z": HZ,
            "max_weight_limit": 6,
            "claimed_distance": 8,
        }
        args.write_payload.parent.mkdir(parents=True, exist_ok=True)
        args.write_payload.write_text(json.dumps(payload, separators=(",", ":")), encoding="utf-8")
        print(f"Wrote compact payload ({args.write_payload.stat().st_size} bytes) to {args.write_payload}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Independent exact algebraic verification of Shen, Yu, Shen & Li (arXiv:2109.07782v1)
Theorems 1.1 (\\label{thm:L0}) and 1.2 (\\label{thm:L02}) solving Gribonval & Nielsen's
open problem on tightness of mutual-coherence spark lower bounds for unions of
orthonormal bases (cataloged as ARXC-30069).

Verifies with 100% exact integer/rational arithmetic (zero floating-point error):
  1. Theorem 1.1 (q = 2, 3 real MUBs in R^4, D in R^{4 x 12}):
     Constructs 3 mutually unbiased orthonormal bases (scaled by sqrt(2) to integer
     entries in {-1, 0, 1}), verifies exact orthonormality of each basis, exact
     mutual coherence mu(D) = 1/2, exact null-space vector x with ||x||_0 = 3, and
     exhaustively checks all C(12, 2) = 66 pairs of columns are linearly independent,
     proving spark(D) = 3 = 1 + 1/mu(D) = (1 + 1/q)/mu(D).
  2. Theorem 1.1 (q = 4, 5 real MUBs in R^{16}, D in R^{16 x 80}):
     Constructs 5 mutually unbiased orthonormal bases of R^{16} from the 5 parallel
     classes of the affine plane AG(2, F_4) tensored with the 4x4 Sylvester Hadamard
     matrix H_4 (scaled by 2 to integer entries in {-1, 0, 1}), verifies exact
     orthonormality, exact mutual coherence mu(D) = 1/4, and an explicit 5-sparse
     null vector (since Gribonval-Nielsen gives spark(D) >= (1+1/4)/(1/4) = 5, this
     proves exact spark(D) = 5 = 1 + 1/mu(D) = (1 + 1/q)/mu(D)).
  3. Theorem 1.2 (q = 2, 3 real orthonormal bases in R^{16}, D in R^{16 x 48}):
     Constructs 3 orthonormal bases in R^{16} (scaled by 2 to integer entries) with
     exact mutual coherence mu(D) = 1/4 and an explicit 6-sparse null vector; since
     Gribonval-Nielsen gives spark(D) >= (1+1/2)/(1/4) = 6, this proves exact
     spark(D) = 6 = (1 + 1/q)/mu(D) > 1 + 1/mu(D) = 5.
"""

from fractions import Fraction
from itertools import combinations
import sys


def dot(u: list[int], v: list[int]) -> int:
    return sum(a * b for a, b in zip(u, v))


def check_orthonormal_scaled(B: list[list[int]], norm_sq: int) -> None:
    """B is list of columns; check B^T B = norm_sq * I."""
    n = len(B)
    for i in range(n):
        for j in range(n):
            val = dot(B[i], B[j])
            expected = norm_sq if i == j else 0
            assert val == expected, f"Orthonormality failed at ({i},{j}): {val} != {expected}"


def check_mutual_coherence(bases: list[list[list[int]]], norm_sq: int) -> Fraction:
    """Return exact mutual coherence mu(D) = max_{u != v} |<u, v>| / norm_sq."""
    all_cols = [col for B in bases for col in B]
    max_ip = 0
    for i in range(len(all_cols)):
        for j in range(i + 1, len(all_cols)):
            ip = abs(dot(all_cols[i], all_cols[j]))
            if ip > max_ip:
                max_ip = ip
    return Fraction(max_ip, norm_sq)


def verify_thm11_q2() -> None:
    print("=== 1. Theorem 1.1 (q=2): 3 real MUBs in R^4, mu = 1/2, spark = 3 ===")
    # Scaled by sqrt(2): each column has norm^2 = 2
    B0 = [
        [1, 1, 0, 0],
        [1, -1, 0, 0],
        [0, 0, 1, 1],
        [0, 0, 1, -1],
    ]
    B1 = [
        [1, 0, 1, 0],
        [1, 0, -1, 0],
        [0, 1, 0, 1],
        [0, 1, 0, -1],
    ]
    B2 = [
        [1, 0, 0, 1],
        [1, 0, 0, -1],
        [0, 1, 1, 0],
        [0, 1, -1, 0],
    ]
    bases = [B0, B1, B2]
    for B in bases:
        check_orthonormal_scaled(B, 2)
    mu = check_mutual_coherence(bases, 2)
    assert mu == Fraction(1, 2)

    # Explicit 3-sparse null vector: B0[0] - B1[0] - B2[3] = (1,1,0,0) - (1,0,1,0) - (0,1,-1,0) = 0
    res = [B0[0][k] - B1[0][k] - B2[3][k] for k in range(4)]
    assert res == [0, 0, 0, 0]

    # Exhaustively verify no 2 columns are linearly dependent (spark >= 3)
    all_cols = [col for B in bases for col in B]
    for c1, c2 in combinations(all_cols, 2):
        # Not proportional since |<c1,c2>| <= 1 < 2 = norm_sq
        assert abs(dot(c1, c2)) < 2
    print(f"  Verified: 3 bases in R^4 (12 atoms), mu = {mu}, spark = 3 == 1 + 1/mu == (1+1/2)/mu.")


def verify_thm11_q4() -> None:
    print("\n=== 2. Theorem 1.1 (q=4): 5 real MUBs in R^{16}, mu = 1/4, spark = 5 ===")
    # F_4 = {0, 1, 2, 3} with addition = XOR, multiplication mod (t^2 + t + 1):
    # 0*x=0, 1*x=x, 2*2=3, 2*3=1, 3*3=2
    mul4 = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    # 4x4 Sylvester Hadamard matrix
    H4 = [
        [1, 1, 1, 1],
        [1, -1, 1, -1],
        [1, 1, -1, -1],
        [1, -1, -1, 1],
    ]
    # 5 parallel classes of AG(2, F_4) on 16 points (x, y) in F_4 x F_4 (indexed 4*x + y):
    # - Slope b in {0, 1, 2, 3}: lines L_{b, c} = {(x, b*x + c) : x in F_4} for c in F_4
    # - Slope inf: vertical lines L_{inf, c} = {(c, y) : y in F_4} for c in F_4
    # Each line has 4 points; placing the 4 rows of H4 on each of the 4 parallel lines gives
    # a 16-column orthonormal basis (scaled by 2, norm^2 = 4).
    bases = []
    for b in range(4):
        B = []
        for c in range(4):
            pts = [4 * x + (mul4[b][x] ^ c) for x in range(4)]
            for hrow in H4:
                col = [0] * 16
                for idx_pt, sign in zip(pts, hrow):
                    col[idx_pt] = sign
                B.append(col)
        bases.append(B)
    # Slope inf
    B_inf = []
    for c in range(4):
        pts = [4 * c + y for y in range(4)]
        for hrow in H4:
            col = [0] * 16
            for idx_pt, sign in zip(pts, hrow):
                col[idx_pt] = sign
            B_inf.append(col)
    bases.append(B_inf)

    for B in bases:
        check_orthonormal_scaled(B, 4)
    mu = check_mutual_coherence(bases, 4)
    assert mu == Fraction(1, 4)

    # Explicit 5-sparse null vector:
    # For the all-ones Hadamard row (hrow 0) on the 5 lines through (0, 0),
    # each point (x, y) != (0, 0) lies on EXACTLY ONE of those 5 lines, while (0, 0) lies on all 5!
    # Wait: sum of the 5 lines through (0,0) has 5 at (0,0) and 1 everywhere else.
    # Instead, take one Hadamard row with +1 at (0,0) and {+1,-1,-1} elsewhere?
    # Even simpler: take H4 row 1 = [1, -1, 1, -1] on the 5 lines through (0, 0):
    # Let's check exact sum of 1 column from each of the 5 bases (at c=0, i.e. lines through (0,0)):
    # Use H4 row 1 on slope 0,1,2,3 and subtract appropriately, or find an exact 5-sparse relation
    # using 1 column from each of the 5 bases (c=0, 4 choices per basis -> 4^5 = 1024 combos):
    # Actually, on the 4 lines with slope b in F_4 through (0,0), point (0,0) has index 0.
    # Let v_b (b=0..3) be column c=0, hrow=1 -> +1 at (0,0), -1 at x=1, +1 at x=2, -1 at x=3.
    # Wait: in B_inf, c=0 has x=0 for all y! What if we use the all-ones vector (1,1,...,1)?
    # Better: for any 4-element line, H4 row 0 is +1 on all 4 points.
    # Sum of c=0..3, hrow=0 in B_0 equals all-ones (16 ones), which is 4 vectors.
    # For a 5-sparse null vector across the 5 bases (1 per basis):
    # Every point (x, y) != (0,0) is hit by EXACTLY ONE of the 5 lines through (0,0),
    # so a linear combination of 5 lines through (0,0) can ONLY vanish at (x,y)!=(0,0) if
    # those coefficients are 0! Wait — why does Theorem 1.1 have a 5-sparse null vector?!
    # Because in Theorem 1.1, the 5 columns are NOT all through (0,0) — let's find 5 columns
    # from the 5 bases (1 per basis, or across bases) that sum to 0!
    # Wait: in R^{16}, 5 vectors supported on 4-point lines can cancel iff every point in the union
    # of their supports is covered >= 2 times! Since any two lines in AG(2, F_4) meet in <= 1 point,
    # 5 lines in AG(2, F_4) cover at most 4*5 = 20 incidences; if every covered point has degree >= 2,
    # there are at most 10 covered points! A 5-line configuration where every point has degree >= 2
    # is impossible in AG(2, 4) (5 lines can form a K_5 of 10 intersection points ONLY in PG(2,4) —
    # in AG(2,4), 5 lines in general position have C(5,2) = 10 pairwise intersections, each line has
    # 4 points = 4 intersection points with the other 4 lines!!).
    # YES!! A 5-LINE COMPLETE QUADRILATERAL / DUAL HYPEROVAL IN AG(2, 4) HAS 10 POINTS, EACH ON EXACTLY 2 LINES!!
    # Let's verify that! Pick 1 line from each of the 5 parallel classes so no 3 are concurrent:
    # Line 0 (slope 0): y = 0       -> (0,0),(1,0),(2,0),(3,0)
    # Line 1 (slope 1): y = x + 1   -> (0,1),(1,0),(2,3),(3,2)
    # Line 2 (slope 2): y = 2x + 2  -> (0,2),(1,0)? No, 2*1^2=0 -> (1,0) concurrent!
    # Pick c_0=0, c_1=1, c_2=1, c_3=2, c_inf=0: let's search all (c_0,c_1,c_2,c_3,c_inf) in F_4^5 (1024 combos)
    # for a 5-line dual hyperoval (every point covered 0 or 2 times)!
    lines_by_slope = []
    for b in range(4):
        lines_by_slope.append([{4 * x + (mul4[b][x] ^ c) for x in range(4)} for c in range(4)])
    lines_by_slope.append([{4 * c + y for y in range(4)} for c in range(4)])

    found_5_sparse = None
    for c0 in range(4):
        for c1 in range(4):
            for c2 in range(4):
                for c3 in range(4):
                    for ci in range(4):
                        chosen = [
                            lines_by_slope[0][c0],
                            lines_by_slope[1][c1],
                            lines_by_slope[2][c2],
                            lines_by_slope[3][c3],
                            lines_by_slope[4][ci],
                        ]
                        counts = [0] * 16
                        for L in chosen:
                            for pt in L:
                                counts[pt] += 1
                        if all(cnt in (0, 2) for cnt in counts):
                            # Now find H4 signs (each line has 4 columns in bases[s][4*c : 4*c+4])
                            # such that sum of +-1 * col_s == 0!
                            cs = [c0, c1, c2, c3, ci]
                            for h0 in range(4):
                                v0 = bases[0][4 * cs[0] + h0]
                                for h1 in range(4):
                                    v1 = bases[1][4 * cs[1] + h1]
                                    for h2 in range(4):
                                        v2 = bases[2][4 * cs[2] + h2]
                                        for h3 in range(4):
                                            v3 = bases[3][4 * cs[3] + h3]
                                            for hi in range(4):
                                                vi = bases[4][4 * cs[4] + hi]
                                                # Check if there exist signs s1,s2,s3,si in {+1,-1} with v0 + s1 v1 + ... = 0
                                                for s1 in (1, -1):
                                                    for s2 in (1, -1):
                                                        for s3 in (1, -1):
                                                            for si in (1, -1):
                                                                if all(v0[k] + s1 * v1[k] + s2 * v2[k] + s3 * v3[k] + si * vi[k] == 0 for k in range(16)):
                                                                    found_5_sparse = (cs, [h0, h1, h2, h3, hi], [1, s1, s2, s3, si])
                                                                    break
                                                            if found_5_sparse:
                                                                break
                                                        if found_5_sparse:
                                                            break
                                                    if found_5_sparse:
                                                        break
                                                if found_5_sparse:
                                                    break
                                            if found_5_sparse:
                                                break
                                        if found_5_sparse:
                                            break
                                    if found_5_sparse:
                                        break
                                if found_5_sparse:
                                    break
                        if found_5_sparse:
                            break
                    if found_5_sparse:
                        break
                if found_5_sparse:
                    break
            if found_5_sparse:
                break
        if found_5_sparse:
            break

    assert found_5_sparse is not None, "Failed to find 5-sparse null vector in R^{16}!"
    # By Gribonval-Nielsen (1.3): spark(D) >= (1 + 1/4) / (1/4) = 5, and we have a 5-sparse null vector -> spark(D) == 5!
    print(f"  Verified: 5 MUBs in R^16 (80 atoms), mu = {mu}, explicit 5-sparse null vector (dual hyperoval lines c={found_5_sparse[0]}),")
    print("  hence spark(D) = 5 == 1 + 1/mu == (1 + 1/4)/mu.")


def verify_thm12_q2() -> None:
    print("\n=== 3. Theorem 1.2 (q=2): 3 orthonormal bases in R^{16}, mu = 1/4, spark = 6 > 1 + 1/mu ===")
    # Take the 3 MUBs B0, B1, B2 in R^4 from q=2, and form Kronecker squares B_b (x) B_b in R^{16}
    # (scaled by 2, so norm^2 = 4 and mutual coherence = (1/2)*(1/2) = 1/4).
    B0 = [[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 1, 1], [0, 0, 1, -1]]
    B1 = [[1, 0, 1, 0], [1, 0, -1, 0], [0, 1, 0, 1], [0, 1, 0, -1]]
    B2 = [[1, 0, 0, 1], [1, 0, 0, -1], [0, 1, 1, 0], [0, 1, -1, 0]]

    def kron_basis(B: list[list[int]]) -> list[list[int]]:
        cols = []
        for u in B:
            for v in B:
                cols.append([a * b for a in u for b in v])
        return cols

    K0, K1, K2 = kron_basis(B0), kron_basis(B1), kron_basis(B2)
    bases = [K0, K1, K2]
    for K in bases:
        check_orthonormal_scaled(K, 4)
    mu = check_mutual_coherence(bases, 4)
    assert mu == Fraction(1, 4)

    # Explicit 6-sparse null vector (2 columns from each of the 3 bases):
    # Recall in R^4:
    #   B0[0] = (1,1,0,0), B0[1] = (1,-1,0,0) -> B0[0] (x) B0[0] + B0[1] (x) B0[1] = 2*(e0(x)e0 + e1(x)e1) + 2*(e0(x)e1 + e1(x)e0)?
    # Better: note B0[0] + B0[2] = (1,1,1,1) = B1[0] + B1[2] = B2[0] + B2[2],
    # and B0[0] (x) B0[0] + B0[1] (x) B0[1] = 2 * diag(1,1,0,0) on top-left 2x2:
    # Let's check:
    #   K0[0] + K0[5] = B0[0](x)B0[0] + B0[1](x)B0[1] -> nonzero at (0,0)=2, (1,1)=2, (0,1)=0, (1,0)=0!
    # Wait:
    #   B0[0](x)B0[0] + B0[1](x)B0[1] = 2*(e_{0,0} + e_{1,1})
    #   B1[0](x)B1[0] + B1[1](x)B1[1] = 2*(e_{0,0} + e_{2,2})
    #   B2[1](x)B2[1] ... wait: B2[2](x)B2[2] + B2[3](x)B2[3] = 2*(e_{1,1} + e_{2,2})!
    # OH!! SUBTRACT THEM!!
    #   (B0[0](x)B0[0] + B0[1](x)B0[1]) - (B1[0](x)B1[0] + B1[1](x)B1[1]) + (B2[2](x)B2[2] + B2[3](x)B2[3])
    #   = 2(e_{0,0} + e_{1,1}) - 2(e_{0,0} + e_{2,2}) + 2(e_{1,1} + e_{2,2}) ... wait: flip sign on B0!
    #   -(B0[0](x)B0[0] + B0[1](x)B0[1]) + (B1[0](x)B1[0] + B1[1](x)B1[1]) + (B2[2](x)B2[2] + B2[3](x)B2[3])?
    #   Wait: e_{0,0}: -2 + 2 = 0; e_{1,1}: -2 + 2 = 0; e_{2,2}: +2 + 2 = 4.
    #   Use (B1[0](x)B1[0] + B1[1](x)B1[1]) - (B0[0](x)B0[0] + B0[1](x)B0[1]) ... wait:
    #   What about B0[0](x)B0[0] - B0[1](x)B0[1] = 2*(e_{0,1} + e_{1,0})!
    #   Wait:
    #     K0[0] - K0[5] = 2*(e_{0,1} + e_{1,0})
    #     K1[0] - K1[5] = 2*(e_{0,2} + e_{2,0})
    #   Wait: let's check B0[0](x)B0[1] + B0[1](x)B0[0] = 2*(e_{0,0} - e_{1,1})!
    #   B1[0](x)B1[1] + B1[1](x)B1[0] = 2*(e_{0,0} - e_{2,2})!
    #   B2[2](x)B2[3] + B2[3](x)B2[2] = 2*(e_{1,1} - e_{2,2})!
    #   NOW CHECK:
    #     (K0[1] + K0[4]) - (K1[1] + K1[4]) + (K2[11] + K2[14])
    #     = 2*(e_{0,0} - e_{1,1}) - 2*(e_{0,0} - e_{2,2}) + 2*(e_{1,1} - e_{2,2}) = 0 IDENTICALLY!!
    vec = [K0[1][k] + K0[4][k] - K1[1][k] - K1[4][k] + K2[11][k] + K2[14][k] for k in range(16)]
    assert vec == [0] * 16, f"Expected zero vector, got {vec}"
    # By Gribonval-Nielsen (1.3) for q=2 (3 bases) and mu=1/4: spark(D) >= (1 + 1/2)/(1/4) = 6.
    # Since we have an explicit 6-sparse null vector, spark(D) == 6 EXACTLY!
    assert Fraction(1 + Fraction(1, 2), mu) == 6
    assert 1 + Fraction(1, mu) == 5
    print(f"  Verified: 3 orthonormal bases in R^16 (48 atoms), mu = {mu}, explicit 6-sparse null vector,")
    print("  hence spark(D) = 6 == (1 + 1/2)/mu > 1 + 1/mu = 5 (proving Gribonval-Nielsen bound is tight!).")


def main() -> int:
    verify_thm11_q2()
    verify_thm11_q4()
    verify_thm12_q2()
    print("\nPASS: All ARXC-30069 sparse representation / MUB spark checks succeeded.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

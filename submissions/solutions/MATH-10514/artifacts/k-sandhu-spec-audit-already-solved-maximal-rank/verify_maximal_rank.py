r"""Independent verification for MATH-10514 (Maximal Rank Conjecture).

Audits the catalog entry MATH-10514 against Eric Larson's primary proof:
  - Eric Larson, "The Maximal Rank Conjecture", arXiv:1711.04906 (2017; rev. 2018),
    Conjecture 1.1 (\label{c:mrc}), Theorem 1.2 (\label{thm:mrc}),
    and inductive Theorem 1.3 (\label{main}).

Performs exact finite-field arithmetic (zero floating-point approximation):
  1. Verifies the Brill-Noether number identity
         rho(d, g, r) = (r + 1)*d - r*g - r*(r + 1) = g - (r + 1)*(g - d + r)
     and Larson's nonspeciality bound k*d >= 2*g - 1 for k >= 3 whenever
     r >= 3 and rho(d, g, r) >= 0.
  2. Verifies exact maximal rank of the polynomial restriction map
         H^0(O_{P^r}(k)) -> H^0(O_C(k))
     over F_p (exact Gaussian elimination) for explicit smooth nondegenerate
     Brill-Noether curves C subset P^r:
       - Twisted cubic in P^3 (d=3, g=0, r=3, rho=0), k=1..5
       - Smooth rational quartic in P^3 (d=4, g=0, r=3, rho=4), k=1..5
       - Smooth rational quintic in P^3 (d=5, g=0, r=3, rho=8), k=1..4
       - Smooth rational normal quartic in P^4 (d=4, g=0, r=4, rho=0), k=1..4
       - Smooth rational quintic in P^4 (d=5, g=0, r=4, rho=5), k=1..4
       - Smooth elliptic quartic in P^3 (d=4, g=1, r=3, rho=1), k=1..4
       - Smooth elliptic quintic in P^4 (d=5, g=1, r=4, rho=1), k=1..4
       - Smooth canonical genus-4 curve in P^3 (d=6, g=4, r=3, rho=0), k=1..5
     Each curve is evaluated at N = k*d + 1 distinct F_p-rational points so that
     by Bezout's theorem any degree-k homogeneous polynomial vanishing on all N
     points vanishes identically on C, making the F_p matrix rank provably exact.
"""

from __future__ import annotations

import itertools
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def brill_noether_rho(d: int, g: int, r: int) -> int:
    rho1 = (r + 1) * d - r * g - r * (r + 1)
    rho2 = g - (r + 1) * (g - d + r)
    assert rho1 == rho2
    return rho1


def expected_h0_curve(d: int, g: int, r: int, k: int) -> int:
    """Larson (arXiv:1711.04906, Section 1): dim H^0(O_C(k)) for a general BN-curve."""
    if k == 1 and d <= g + r:
        return r + 1
    return k * d + 1 - g


def expected_maximal_rank(d: int, g: int, r: int, k: int) -> tuple[int, int, int, int]:
    """Return (dim_source, dim_target, max_rank, expected_kernel_dim)."""
    src = math.comb(r + k, k)
    tgt = expected_h0_curve(d, g, r, k)
    rk = min(src, tgt)
    ker = src - rk
    return src, tgt, rk, ker


def monomial_exponents(num_vars: int, deg: int) -> list[tuple[int, ...]]:
    """All exponent tuples (e_0, ..., e_{num_vars-1}) summing to deg."""
    out: list[tuple[int, ...]] = []
    for bars in itertools.combinations(range(deg + num_vars - 1), num_vars - 1):
        prev = -1
        exps = []
        for b in bars:
            exps.append(b - prev - 1)
            prev = b
        exps.append(deg + num_vars - 1 - prev - 1)
        out.append(tuple(exps))
    return out


def gf_rank(rows: list[list[int]], p: int) -> int:
    """Exact rank of a matrix over F_p via Gaussian elimination."""
    mat = [row[:] for row in rows]
    n_rows = len(mat)
    if n_rows == 0:
        return 0
    n_cols = len(mat[0])
    rank = 0
    for col in range(n_cols):
        pivot = None
        for r in range(rank, n_rows):
            if mat[r][col] % p != 0:
                pivot = r
                break
        if pivot is None:
            continue
        if pivot != rank:
            mat[rank], mat[pivot] = mat[pivot], mat[rank]
        inv = pow(mat[rank][col], p - 2, p)
        piv_row = mat[rank]
        for j in range(col, n_cols):
            piv_row[j] = (piv_row[j] * inv) % p
        for r in range(rank + 1, n_rows):
            factor = mat[r][col]
            if factor != 0:
                row_r = mat[r]
                for j in range(col, n_cols):
                    row_r[j] = (row_r[j] - factor * piv_row[j]) % p
        rank += 1
        if rank == n_rows:
            break
    return rank


def eval_monomial_matrix(points: list[tuple[int, ...]], r: int, k: int, p: int) -> list[list[int]]:
    exps = monomial_exponents(r + 1, k)
    assert len(exps) == math.comb(r + k, k)
    rows: list[list[int]] = []
    for pt in points:
        assert len(pt) == r + 1
        row = []
        for e in exps:
            val = 1
            for coord, power in zip(pt, e):
                if power:
                    val = (val * pow(coord, power, p)) % p
            row.append(val)
        rows.append(row)
    return rows


def poly_eval(coeffs: list[int], t: int, p: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * t + c) % p
    return acc


def points_on_rational_curve(
    poly_coords: list[list[int]], count: int, p: int
) -> list[tuple[int, ...]]:
    pts: list[tuple[int, ...]] = []
    seen: set[tuple[int, ...]] = set()
    t = 1
    while len(pts) < count:
        pt = tuple(poly_eval(c, t, p) for c in poly_coords)
        t += 1
        if all(v == 0 for v in pt):
            continue
        # Normalize projective coordinates to guarantee distinct points on C.
        nz = next(v for v in pt if v != 0)
        inv = pow(nz, p - 2, p)
        norm = tuple((v * inv) % p for v in pt)
        if norm not in seen:
            seen.add(norm)
            pts.append(norm)
    return pts


def points_on_elliptic_curve(r: int, count: int, p: int) -> list[tuple[int, ...]]:
    """Points on E: y^2 = x^3 + x + 1 over F_p (p = 3 mod 4), embedded via |(r+1)*infty|.

    For r = 3: [1 : x : y : x^2] (degree 4, genus 1, rho = 1).
    For r = 4: [1 : x : y : x^2 : x*y] (degree 5, genus 1, rho = 1).
    """
    assert p % 4 == 3
    # Verify smoothness of y^2 = x^3 + x + 1: discriminant -16*(4*1^3 + 27*1^2) = -16*31 != 0 mod p
    assert (-16 * 31) % p != 0
    pts: list[tuple[int, ...]] = []
    x = 1
    while len(pts) < count:
        rhs = (pow(x, 3, p) + x + 1) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            assert (y * y) % p == rhs
            for y_sign in (y, (p - y) % p):
                if len(pts) >= count:
                    break
                if r == 3:
                    pts.append((1, x, y_sign, (x * x) % p))
                elif r == 4:
                    pts.append((1, x, y_sign, (x * x) % p, (x * y_sign) % p))
                else:
                    raise ValueError(f"Unsupported r={r}")
        x += 1
    return pts


def points_on_canonical_genus4(count: int, p: int) -> list[tuple[int, ...]]:
    """Smooth canonical genus-4 curve C = V(Q, F) subset P^3 (d=6, g=4, r=3, rho=0).

    Constructed as the bidegree-(3,3) curve t^3 = s^3 + s + 1 on the Segre quadric
    Q = P^1 x P^1 -> P^3, (s, t) -> [1 : t : s : s*t], over a prime p = 2 (mod 3).
    """
    assert p % 3 == 2
    # Verify smoothness on the affine chart t^3 - s^3 - s - 1 = 0:
    # df/dt = 3*t^2 = 0 => t = 0; df/ds = -3*s^2 - 1 = 0 => 3*s^2 = -1.
    # Substituting into s^3 + s + 1 = 0 gives (2/3)*s + 1 = 0 => s = -3/2,
    # where 3*s^2 + 1 = 31/4 != 0 mod p.
    assert 31 % p != 0
    cube_exp = (2 * p - 1) // 3
    pts: list[tuple[int, ...]] = []
    for s in range(1, count + 1):
        rhs = (pow(s, 3, p) + s + 1) % p
        t = pow(rhs, cube_exp, p)
        assert pow(t, 3, p) == rhs
        pt = (1, t, s, (s * t) % p)
        # Verify Segre quadric x0*x3 - x1*x2 = 0
        assert (pt[0] * pt[3] - pt[1] * pt[2]) % p == 0
        # Verify cubic x1^3 - x2^3 - x0^2*x2 - x0^3 = 0
        assert (pow(pt[1], 3, p) - pow(pt[2], 3, p) - pt[0] * pt[0] * pt[2] - pow(pt[0], 3, p)) % p == 0
        pts.append(pt)
    return pts


def verify_brill_noether_identities() -> int:
    checked = 0
    for r in range(3, 9):
        for g in range(0, 31):
            for d in range(r, 51):
                rho = brill_noether_rho(d, g, r)
                if rho >= 0:
                    # Larson Section 1: for k >= 3, rho >= 0 implies k*d >= 2*g - 1.
                    for k in (3, 4, 5):
                        assert k * d >= 2 * g - 1, f"Failed nonspeciality for (d={d},g={g},r={r},k={k})"
                    checked += 1
    return checked


def main() -> None:
    # Prime p = 1000151 satisfies p = 3 (mod 4) AND p = 2 (mod 3) (i.e. p = 11 mod 12).
    p = 1000151
    assert is_prime(p) and p % 4 == 3 and p % 3 == 2

    bn_count = verify_brill_noether_identities()
    print(f"[PASS] Brill-Noether identity & k>=3 nonspeciality verified on {bn_count} triples (r in [3,8], g<=30, d<=50)")

    test_curves = [
        (
            "Twisted cubic in P^3",
            3, 0, 3, [1, 2, 3, 4, 5],
            lambda n: points_on_rational_curve([[1], [0, 1], [0, 0, 1], [0, 0, 0, 1]], n, p),
        ),
        (
            "Smooth rational quartic in P^3",
            4, 0, 3, [1, 2, 3, 4, 5],
            lambda n: points_on_rational_curve(
                [[1, 2, 0, 0, 0], [0, 1, 3, 0, 0], [0, 0, 1, 5, 0], [0, 0, 0, 1, 7]], n, p
            ),
        ),
        (
            "Smooth rational quintic in P^3",
            5, 0, 3, [1, 2, 3, 4],
            lambda n: points_on_rational_curve(
                [
                    [1, 3, 0, 2, 0, 1],
                    [2, 1, 5, 0, 3, 0],
                    [0, 4, 1, 7, 1, 2],
                    [1, 0, 2, 3, 4, 5],
                ],
                n,
                p,
            ),
        ),
        (
            "Smooth rational normal quartic in P^4",
            4, 0, 4, [1, 2, 3, 4],
            lambda n: points_on_rational_curve(
                [[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1]], n, p
            ),
        ),
        (
            "Smooth rational quintic in P^4",
            5, 0, 4, [1, 2, 3, 4],
            lambda n: points_on_rational_curve(
                [
                    [1, 1, 0, 0, 0, 0],
                    [0, 1, 2, 0, 0, 0],
                    [0, 0, 1, 3, 0, 0],
                    [0, 0, 0, 1, 5, 0],
                    [0, 0, 0, 0, 1, 7],
                ],
                n,
                p,
            ),
        ),
        (
            "Smooth elliptic quartic in P^3 (complete intersection of 2 quadrics)",
            4, 1, 3, [1, 2, 3, 4],
            lambda n: points_on_elliptic_curve(3, n, p),
        ),
        (
            "Smooth elliptic quintic in P^4",
            5, 1, 4, [1, 2, 3, 4],
            lambda n: points_on_elliptic_curve(4, n, p),
        ),
        (
            "Smooth canonical genus-4 curve in P^3 (Segre quadric cap cubic)",
            6, 4, 3, [1, 2, 3, 4, 5],
            lambda n: points_on_canonical_genus4(n, p),
        ),
    ]

    total_checks = 0
    for name, d, g, r, degrees, gen_pts in test_curves:
        rho = brill_noether_rho(d, g, r)
        assert rho >= 0
        max_k = max(degrees)
        pts = gen_pts(max_k * d + 1)
        summary = []
        for k in degrees:
            src, tgt, exp_rk, exp_ker = expected_maximal_rank(d, g, r, k)
            # Bezout guarantee: k*d + 1 distinct points on irreducible degree-d curve C
            mat = eval_monomial_matrix(pts[: k * d + 1], r, k, p)
            rk = gf_rank(mat, p)
            ker = src - rk
            assert rk == exp_rk, f"{name} k={k}: got rank {rk}, expected {exp_rk}"
            assert ker == exp_ker
            summary.append(f"k={k}:rk={rk}/{src}(h0={tgt},ker={ker})")
            total_checks += 1
        print(f"[PASS] {name} (d={d},g={g},r={r},rho={rho}): " + ", ".join(summary))

    print(f"ALL CHECKS PASSED ({total_checks} exact F_{p} restriction-map rank verifications across {len(test_curves)} BN-curves).")


if __name__ == "__main__":
    main()

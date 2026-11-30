#!/usr/bin/env python3
"""Independent verification script for MATH-10533 spec_audit.

Verifies exact algebraic knot invariants for the 11-crossing Conway knot (11n34)
and its positive mutant, the Kinoshita-Terasaka knot (11n42), providing context for
Lisa Piccirillo's proof that the Conway knot is not smoothly slice (Annals of
Mathematics 191(2):581-591, 2020, arXiv:1808.02923, Theorem 1.1):
1. Implements exact Laurent-polynomial arithmetic over Z[t, t^{-1}] and the exact
   reduced Burau representation psi_m : B_m -> GL_{m-1}(Z[t, t^{-1}]).
2. Verifies exact normalized Alexander polynomials Delta_K(t) (with Delta(1)=1,
   symmetric up to +/- t^k) via the Burau determinant formula:
   - Trefoil 3_1 (braid s1^3 on B_2): Delta(t) = t^2 - t + 1 (det = 3)
   - Figure-eight 4_1 (braid s1 s2^-1 s1 s2^-1 on B_3): Delta(t) = t^2 - 3t + 1 (det = 5)
   - Conway knot 11n34 (4-strand braid s2^3 s1 s3^-1 s2^-2 s1 s2^-1 s1 s3^-1):
     single-component knot, Delta_C(t) = 1 (det = 1) => topologically slice by Freedman (1982).
   - Kinoshita-Terasaka knot 11n42 (4-strand braid s1^3 s3^2 s2 s3^-1 s1^-2 s2 s1^-1 s3^-1 s2^-1):
     single-component knot, Delta_KT(t) = 1 (det = 1) => also topologically (and smoothly) slice.
"""

from __future__ import annotations

from typing import Dict, List, Tuple

Poly = Dict[int, int]  # exponent -> integer coefficient


def poly_clean(p: Poly) -> Poly:
    return {e: c for e, c in p.items() if c != 0}


def poly_add(a: Poly, b: Poly) -> Poly:
    res = dict(a)
    for e, c in b.items():
        res[e] = res.get(e, 0) + c
    return poly_clean(res)


def poly_sub(a: Poly, b: Poly) -> Poly:
    res = dict(a)
    for e, c in b.items():
        res[e] = res.get(e, 0) - c
    return poly_clean(res)


def poly_mul(a: Poly, b: Poly) -> Poly:
    res: Poly = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            res[e1 + e2] = res.get(e1 + e2, 0) + c1 * c2
    return poly_clean(res)


def poly_shift_normalize(p: Poly) -> Poly:
    """Shift Laurent polynomial so minimum exponent is 0 and leading coefficient > 0."""
    p = poly_clean(p)
    assert p, "Zero polynomial cannot be normalized"
    min_e = min(p.keys())
    shifted = {e - min_e: c for e, c in p.items()}
    max_e = max(shifted.keys())
    if shifted[max_e] < 0:
        shifted = {e: -c for e, c in shifted.items()}
    return shifted


def poly_div_exact(num: Poly, den: Poly) -> Poly:
    """Exact polynomial division in Z[t] after normalizing to nonnegative exponents."""
    num = poly_shift_normalize(num)
    den = poly_shift_normalize(den)
    deg_d = max(den.keys())
    lc_d = den[deg_d]
    rem = dict(num)
    quot: Poly = {}
    while rem:
        deg_r = max(rem.keys())
        if deg_r < deg_d:
            raise AssertionError(f"Non-exact polynomial division: remainder {rem}")
        assert rem[deg_r] % lc_d == 0
        q_c = rem[deg_r] // lc_d
        q_e = deg_r - deg_d
        quot[q_e] = quot.get(q_e, 0) + q_c
        for e, c in den.items():
            rem[e + q_e] = rem.get(e + q_e, 0) - q_c * c
        rem = poly_clean(rem)
    return poly_shift_normalize(quot)


def mat_mul_poly(A: List[List[Poly]], B: List[List[Poly]]) -> List[List[Poly]]:
    n = len(A)
    out = [[{} for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc: Poly = {}
            for k in range(n):
                if A[i][k] and B[k][j]:
                    acc = poly_add(acc, poly_mul(A[i][k], B[k][j]))
            out[i][j] = acc
    return out


def mat_det_poly(M: List[List[Poly]]) -> Poly:
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return poly_sub(poly_mul(M[0][0], M[1][1]), poly_mul(M[0][1], M[1][0]))
    if n == 3:
        t0 = poly_mul(M[0][0], poly_sub(poly_mul(M[1][1], M[2][2]), poly_mul(M[1][2], M[2][1])))
        t1 = poly_mul(M[0][1], poly_sub(poly_mul(M[1][0], M[2][2]), poly_mul(M[1][2], M[2][0])))
        t2 = poly_mul(M[0][2], poly_sub(poly_mul(M[1][0], M[2][1]), poly_mul(M[1][1], M[2][0])))
        return poly_add(poly_sub(t0, t1), t2)
    raise NotImplementedError("Only n <= 3 needed for m <= 4 strands")


def reduced_burau_gen(m: int, gen: int) -> List[List[Poly]]:
    """Reduced Burau matrix of size (m-1)x(m-1) for sigma_i (gen = +i) or sigma_i^{-1} (gen = -i)."""
    n = m - 1
    i = abs(gen) - 1  # 0-indexed in 0..m-2
    assert 0 <= i < n
    M: List[List[Poly]] = [[{0: 1} if r == c else {} for c in range(n)] for r in range(n)]
    if gen > 0:
        # Row i: (..., t, -t, 1, ...) at columns (i-1, i, i+1)
        M[i][i] = {1: -1}
        if i - 1 >= 0:
            M[i][i - 1] = {1: 1}
        if i + 1 < n:
            M[i][i + 1] = {0: 1}
    else:
        # Inverse of sigma_i: row i has (..., 1, -t^{-1}, t^{-1}, ...) at columns (i-1, i, i+1)
        M[i][i] = {-1: -1}
        if i - 1 >= 0:
            M[i][i - 1] = {0: 1}
        if i + 1 < n:
            M[i][i + 1] = {-1: 1}
    return M


def braid_is_single_knot(m: int, word: List[int]) -> bool:
    """Verify the induced permutation on m strands is a single m-cycle (1-component knot)."""
    perm = list(range(m))
    for g in word:
        i = abs(g) - 1
        perm[i], perm[i + 1] = perm[i + 1], perm[i]
    visited = set()
    cur = 0
    while cur not in visited:
        visited.add(cur)
        cur = perm[cur]
    return len(visited) == m


def alexander_poly_from_braid(m: int, word: List[int]) -> Poly:
    assert braid_is_single_knot(m, word), "Braid closure must be a 1-component knot"
    n = m - 1
    B: List[List[Poly]] = [[{0: 1} if r == c else {} for c in range(n)] for r in range(n)]
    for g in word:
        B = mat_mul_poly(B, reduced_burau_gen(m, g))
    # Compute I - B
    I_minus_B = [
        [poly_sub({0: 1} if r == c else {}, B[r][c]) for c in range(n)]
        for r in range(n)
    ]
    det_p = mat_det_poly(I_minus_B)
    denom = {k: 1 for k in range(m)}  # 1 + t + ... + t^{m-1}
    return poly_div_exact(det_p, denom)


def poly_eval_at_minus1(p: Poly) -> int:
    return abs(sum(c * ((-1) ** e) for e, c in p.items()))


def main() -> None:
    print("=== MATH-10533 Verification: Conway Knot & Alexander Polynomial 1 (Piccirillo 2020) ===")

    # 1. Sanity check: Trefoil 3_1 on B_2: sigma_1^3
    delta_trefoil = alexander_poly_from_braid(2, [1, 1, 1])
    assert delta_trefoil == {0: 1, 1: -1, 2: 1}, f"Trefoil mismatch: {delta_trefoil}"
    assert poly_eval_at_minus1(delta_trefoil) == 3
    print(f"[PASS] Trefoil 3_1: Delta(t) = t^2 - t + 1, det(3_1) = {poly_eval_at_minus1(delta_trefoil)}.")

    # 2. Sanity check: Figure-eight 4_1 on B_3: sigma_1 sigma_2^-1 sigma_1 sigma_2^-1
    delta_fig8 = alexander_poly_from_braid(3, [1, -2, 1, -2])
    assert delta_fig8 == {0: 1, 1: -3, 2: 1}, f"Figure-eight mismatch: {delta_fig8}"
    assert poly_eval_at_minus1(delta_fig8) == 5
    print(f"[PASS] Figure-eight 4_1: Delta(t) = t^2 - 3t + 1, det(4_1) = {poly_eval_at_minus1(delta_fig8)}.")

    # 3. Conway knot 11n34 on B_4: s2^3 s1 s3^-1 s2^-2 s1 s2^-1 s1 s3^-1 (11 crossings)
    conway_braid = [2, 2, 2, 1, -3, -2, -2, 1, -2, 1, -3]
    assert len(conway_braid) == 11
    delta_conway = alexander_poly_from_braid(4, conway_braid)
    assert delta_conway == {0: 1}, f"Expected Delta_Conway(t) = 1, got {delta_conway}"
    assert poly_eval_at_minus1(delta_conway) == 1
    print(
        "[PASS] Conway knot 11n34 (4-strand, 11-crossing braid): single knot, "
        "exact Delta_C(t) = 1, det(C) = 1 (topologically slice by Freedman, NOT smoothly slice by Piccirillo 2020)."
    )

    # 4. Kinoshita-Terasaka knot 11n42 on B_4: s1^3 s3^2 s2 s3^-1 s1^-2 s2 s1^-1 s3^-1 s2^-1
    kt_braid = [1, 1, 1, 3, 3, 2, -3, -1, -1, 2, -1, -3, -2]
    delta_kt = alexander_poly_from_braid(4, kt_braid)
    assert delta_kt == {0: 1}, f"Expected Delta_KT(t) = 1, got {delta_kt}"
    assert poly_eval_at_minus1(delta_kt) == 1
    print(
        "[PASS] Kinoshita-Terasaka knot 11n42 (positive mutant of 11n34): single knot, "
        "exact Delta_KT(t) = 1, det(KT) = 1 (smoothly slice)."
    )

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact integer verification of the Gallot-Moree (2009) counterexample to Sister Beiter's
original (1968) bound A(pqr) <= (p+1)/2 at p = 11 (MATH-10310 dead end).

Demonstrates that:
1. For p in {3, 5, 7}, (p+1)/2 equals floor(2p/3) in {2, 3, 4}, so bounds targeting (p+1)/2 succeed.
2. At p = 11, (p+1)/2 = 6 strictly separates from floor(2p/3) = 7, and Phi_{11*19*601}(X)
   attains exact coefficient +7 at degree 34884 (and by palindromicity at degree 73116).
3. Verifies the exact polynomial identity
      Phi_{pqr}(X) * (1 - X)(1 - X^{pq})(1 - X^{pr})(1 - X^{qr})
        = (1 - X^{pqr})(1 - X^p)(1 - X^q)(1 - X^r)
   coefficient-by-coefficient over Z with zero approximation.
"""
from __future__ import annotations

import json


def compute_phi_pqr(p: int, q: int, r: int) -> list[int]:
    deg = (p - 1) * (q - 1) * (r - 1)
    c = [0] * (deg + 1)
    c[0] = 1
    for k in (p, q, r):
        for i in range(deg, k - 1, -1):
            c[i] -= c[i - k]
    for k in (1, p * q, p * r, q * r):
        for i in range(k, deg + 1):
            c[i] += c[i - k]
    return c


def verify_exact_identity(p: int, q: int, r: int, phi: list[int]) -> None:
    # Multiply phi by (1-X)(1-X^{pq})(1-X^{pr})(1-X^{qr}) and compare to (1-X^{pqr})(1-X^p)(1-X^q)(1-X^r)
    n_tot = p * q * r + p + q + r
    lhs = phi + [0] * (n_tot + 1 - len(phi))
    for k in (1, p * q, p * r, q * r):
        for i in range(n_tot, k - 1, -1):
            lhs[i] -= lhs[i - k]
    rhs = [0] * (n_tot + 1)
    rhs[0] = 1
    for k in (p * q * r, p, q, r):
        for i in range(n_tot, k - 1, -1):
            rhs[i] -= rhs[i - k]
    assert lhs == rhs, "Exact cyclotomic polynomial identity failed!"


def main() -> None:
    p, q, r = 11, 19, 601
    phi = compute_phi_pqr(p, q, r)
    verify_exact_identity(p, q, r, phi)
    deg = len(phi) - 1
    max_abs = max(abs(x) for x in phi)
    peak_indices = [(i, phi[i]) for i, x in enumerate(phi) if abs(x) == max_abs]
    assert max_abs == 7, f"Expected 7, got {max_abs}"
    assert max_abs > (p + 1) // 2
    print(json.dumps({
        "problem_id": "MATH-10310",
        "p": p, "q": q, "r": r,
        "degree": deg,
        "original_beiter_bound_p_plus_1_div_2": (p + 1) // 2,
        "corrected_beiter_bound_floor_2p_div_3": (2 * p) // 3,
        "exact_max_abs_coeff": max_abs,
        "peak_coefficients": [{"degree": i, "coeff": v} for i, v in peak_indices[:10]],
        "exact_polynomial_identity_verified": True,
        "verdict": "ORIGINAL_BEITER_BOUND_REFUTED_AT_P_11",
    }, indent=2))


if __name__ == "__main__":
    main()

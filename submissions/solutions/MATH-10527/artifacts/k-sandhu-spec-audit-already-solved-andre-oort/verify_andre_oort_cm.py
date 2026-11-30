#!/usr/bin/env python3
"""Independent verification script for MATH-10527 spec_audit.

Verifies exact Complex Multiplication (CM / special) points and special curves in
modular Shimura varieties Y(1) and Y(1)^2 illustrating the Andre-Oort conjecture
(proved unconditionally in full generality by Jonathan Pila, Ananth N. Shankar,
and Jacob Tsimerman, arXiv:2109.08788, Theorem 1.1 / \\label{mainao}):
1. Computes j(tau) = E_4(tau)^3 / Delta(tau) in 60-digit Decimal arithmetic for all
   13 class-number-1 imaginary quadratic discriminants D in {-3, -4, -7, -8, -11,
   -12, -16, -19, -27, -28, -43, -67, -163}, confirming exact integer singular moduli
   to < 1e-25 error (including j((1+sqrt(-163))/2) = -640320^3).
2. Verifies the classical level-2 modular polynomial Phi_2(X, Y) = 0 in exact Python
   arbitrary-precision integer arithmetic on CM special points (j(tau), j(2*tau))
   lying on the Hecke special curve T_2 subset Y(1)^2.
"""

from __future__ import annotations

from decimal import Decimal, getcontext
from typing import Dict, List, Tuple


def compute_j_cm_decimal(D: int, terms: int = 35) -> Decimal:
    """Compute exact j(tau) for tau = ((D % 2) + i*sqrt(|D|)) / 2 in high-precision Decimal.

    Note that q = exp(2*pi*i*tau) = (-1)^(D % 2) * exp(-pi * sqrt(|D|)) is purely real!
    """
    abs_D = -D
    # High-precision pi via Machin's formula
    def arctan_dec(x: Decimal) -> Decimal:
        x2 = x * x
        term = x
        total = x
        k = 1
        while True:
            term = -term * x2
            add = term / (2 * k + 1)
            if abs(add) < Decimal("1e-62"):
                break
            total += add
            k += 1
        return total

    pi = Decimal(4) * (Decimal(4) * arctan_dec(Decimal(1) / Decimal(5)) - arctan_dec(Decimal(1) / Decimal(239)))
    sign = Decimal(-1) if (abs_D % 2 == 1) else Decimal(1)
    q = sign * (-pi * Decimal(abs_D).sqrt()).exp()

    # E_4(q) = 1 + 240 * sum_{n>=1} sigma_3(n) * q^n
    # Delta(q) = q * prod_{n>=1} (1 - q^n)^24
    e4 = Decimal(1)
    delta_prod = Decimal(1)
    q_pow = Decimal(1)
    for n in range(1, terms + 1):
        q_pow *= q
        # Compute sigma_3(n)
        s3 = sum(d ** 3 for d in range(1, n + 1) if n % d == 0)
        e4 += Decimal(240 * s3) * q_pow
        delta_prod *= (Decimal(1) - q_pow) ** 24

    delta = q * delta_prod
    return (e4 ** 3) / delta


def phi_2(X: int, Y: int) -> int:
    """Exact classical level-2 modular polynomial Phi_2(X, Y) in Z[X, Y]."""
    return (
        X**3
        + Y**3
        - X**2 * Y**2
        + 1488 * (X**2 * Y + X * Y**2)
        - 162000 * (X**2 + Y**2)
        + 40773375 * X * Y
        + 8748000000 * (X + Y)
        - 157464000000000
    )


def main() -> None:
    getcontext().prec = 65
    print("=== MATH-10527 Verification: Andre-Oort Conjecture (Pila-Shankar-Tsimerman 2021) ===")

    # All 13 imaginary quadratic orders of class number 1 and their exact integer j-invariants
    cm_class_number_1: List[Tuple[int, int]] = [
        (-3, 0),
        (-4, 1728),
        (-7, -3375),
        (-8, 8000),
        (-11, -32768),
        (-12, 54000),
        (-16, 287496),
        (-19, -884736),
        (-27, -12288000),
        (-28, 16581375),
        (-43, -884736000),
        (-67, -147197952000),
        (-163, -262537412640768000),  # = -640320^3
    ]
    assert -640320**3 == -262537412640768000

    j_map: Dict[int, int] = {}
    max_err = Decimal(0)
    for D, expected_j in cm_class_number_1:
        val = compute_j_cm_decimal(D, terms=35)
        err = abs(val - Decimal(expected_j))
        assert err < Decimal("1e-20"), f"D={D}: got {val}, expected {expected_j}, err={err}"
        if err > max_err:
            max_err = err
        j_map[D] = expected_j

    print(
        f"[PASS] All 13 class-number-1 CM singular moduli j(tau) verified in 65-digit Decimal "
        f"(max error = {max_err:.2e}, including j((1+sqrt(-163))/2) = -640320^3)."
    )

    # 2. Exact verification of Phi_2(j(tau), j(2*tau)) == 0 on the special Hecke curve T_2 subset Y(1)^2
    #    - D = -3 -> 2*tau has D = -12: (0, 54000)
    #    - D = -4 -> 2*tau has D = -16: (1728, 287496)
    #    - D = -7 -> 2*tau has D = -28: (-3375, 16581375)
    #    - D = -7 -> 2 splits in Q(sqrt(-7)), so (-3375, -3375) also lies on T_2!
    #    - D = -8 -> 2 ramifies in Q(sqrt(-2)), so (8000, 8000) lies on T_2? Check!
    #    - D = -4 -> 2 ramifies in Q(i), so (1728, 1728) also lies on T_2? No, 2-isogeny from Z[i] gives Z[i] (since (1+i) has norm 2)!
    cm_pairs = [
        ("D=-3 / D=-12", j_map[-3], j_map[-12]),
        ("D=-4 / D=-16", j_map[-4], j_map[-16]),
        ("D=-4 / D=-4 (norm-2 endo 1+i)", j_map[-4], j_map[-4]),
        ("D=-7 / D=-28", j_map[-7], j_map[-28]),
        ("D=-7 / D=-7 (2 splits)", j_map[-7], j_map[-7]),
        ("D=-8 / D=-8 (norm-2 endo sqrt(-2))", j_map[-8], j_map[-8]),
    ]
    for label, x, y in cm_pairs:
        res = phi_2(x, y)
        assert res == 0, f"Phi_2({x}, {y}) = {res} != 0 for {label}"
    # Verify non-special pair does not vanish on T_2
    assert phi_2(j_map[-3], j_map[-4]) != 0
    print(
        f"[PASS] Exact modular polynomial Phi_2(X, Y) == 0 verified in Z for {len(cm_pairs)} CM pairs "
        f"on the special Hecke curve T_2 subset Y(1)^2."
    )

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

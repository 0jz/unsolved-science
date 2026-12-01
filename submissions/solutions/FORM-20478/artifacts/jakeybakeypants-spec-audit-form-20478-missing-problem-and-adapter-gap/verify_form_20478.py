import json
import math
from fractions import Fraction


def machin_pi_fraction(digits: int = 60) -> Fraction:
    """Compute pi to high precision using exact integer arithmetic (Machin's formula)."""
    scale = 10 ** (digits + 10)

    def arctan_inv(m: int) -> int:
        m2 = m * m
        power = scale // m
        total = power
        sign = -1
        k = 3
        while power > 0:
            power //= m2
            total += sign * (power // k)
            sign = -sign
            k += 2
        return total

    pi_scaled = 4 * (4 * arctan_inv(5) - arctan_inv(239))
    return Fraction(pi_scaled, scale)


def audit_metadata() -> dict:
    spec = {
        "id": "FORM-20478",
        "title": "Open Problems in Geometry",
        "statement": "Peer-reviewed open frontier (2024, 4 citations) in Mathematics \u203a Geometry & Topology. Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs.",
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-20478",
        "criteria": "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero approximation, submitted via reproducible PR.",
    }
    math_tokens = ["=", "<", ">", "\\forall", "\\exists", "conjecture", "theorem", "prove", "bound"]
    token_hits = sum(1 for tok in math_tokens if tok in spec["statement"].lower())
    return {
        "plural_survey_title": spec["title"].startswith("Open Problems"),
        "verifier_pending": "/pending/" in spec["verifier_repo"],
        "statement_math_tokens": token_hits,
        "disjunctive_or_in_criteria": " or " in spec["criteria"].lower(),
        "tier_adapter_mismatch": spec["tier"] == "tier1_formal" and spec["adapter"] == "exact_numeric_verifier",
    }


def demo_finite_exact_bypass() -> dict:
    """Show exact rational verification (error=0) on finite subsets cannot certify universal geometry claims."""
    # 1. Planar lattice triangles: exact Pick formula A = I + B/2 - 1 passes 100% with 0 error.
    planar_tested = 0
    planar_zero_error = 0
    for a in range(1, 9):
        for b in range(0, 8):
            for c in range(1, 8):
                area_exact = Fraction(a * c, 2)
                boundary = a + math.gcd(b, c) + math.gcd(abs(b - a), c)
                interior = 0
                max_x = max(a, b)
                for x in range(0, max_x + 1):
                    for y in range(1, c):
                        if b * y - c * x < 0 and (b - a) * y - c * (x - a) > 0:
                            interior += 1
                pick_pred = Fraction(interior) + Fraction(boundary, 2) - 1
                planar_tested += 1
                if pick_pred == area_exact:
                    planar_zero_error += 1

    # 2. Naive 3D extension V = I + B/2 - 1 on Reeve tetrahedra T_r (I=0, B=4 for all r >= 1):
    # Passes with exact error == 0 at r=6, but fails for all other r in [1, 50].
    reeve_tested = 50
    reeve_passed = 0
    max_abs_err = Fraction(0)
    for r in range(1, reeve_tested + 1):
        vol_exact = Fraction(r, 6)
        vol_pred = Fraction(0) + Fraction(4, 2) - 1
        err = abs(vol_pred - vol_exact)
        if err == 0:
            reeve_passed += 1
        if err > max_abs_err:
            max_abs_err = err

    return {
        "planar_tested": planar_tested,
        "planar_zero_error": planar_zero_error,
        "reeve_tested": reeve_tested,
        "reeve_exact_passes": reeve_passed,
        "reeve_failures": reeve_tested - reeve_passed,
        "reeve_max_exact_error": str(max_abs_err),
        "reeve_max_exact_error_float": float(max_abs_err),
    }


def demo_zero_approximation_impossibility() -> dict:
    """Show continuous geometric observables cannot satisfy literal 'zero approximation' in float64 or bounded rationals."""
    pi_ref = machin_pi_fraction(60)

    # Classic geometry observable: Malfatti vs Greedy 3-circle packing in unit equilateral triangle
    # Greedy area = 11*pi/108; Malfatti area = 3*pi*(2 - sqrt(3))/8
    area_greedy_float = 11.0 * math.pi / 108.0
    area_malfatti_float = 3.0 * math.pi * (2.0 - math.sqrt(3.0)) / 8.0

    pi_float_err = abs(Fraction(math.pi) - pi_ref)
    greedy_ref = Fraction(11, 108) * pi_ref
    greedy_float_err = abs(Fraction(area_greedy_float) - greedy_ref)
    best_rational_pi_err = abs(pi_ref.limit_denominator(10**6) - pi_ref)

    return {
        "greedy_area_float64": round(area_greedy_float, 10),
        "malfatti_area_float64": round(area_malfatti_float, 10),
        "greedy_minus_malfatti": round(area_greedy_float - area_malfatti_float, 10),
        "pi_float64_abs_error": float(pi_float_err),
        "greedy_float64_abs_error": float(greedy_float_err),
        "best_rational_pi_denom_1e6_error": float(best_rational_pi_err),
        "all_strictly_nonzero": bool(pi_float_err > 0 and greedy_float_err > 0 and best_rational_pi_err > 0),
    }


def main() -> None:
    report = {
        "problem_id": "FORM-20478",
        "metadata_audit": audit_metadata(),
        "finite_exact_bypass": demo_finite_exact_bypass(),
        "zero_approx_impossibility": demo_zero_approximation_impossibility(),
    }
    print(json.dumps(report, indent=2))
    assert report["metadata_audit"]["verifier_pending"]
    assert report["metadata_audit"]["tier_adapter_mismatch"]
    assert report["finite_exact_bypass"]["reeve_failures"] == 49
    assert report["zero_approx_impossibility"]["all_strictly_nonzero"]


if __name__ == "__main__":
    main()

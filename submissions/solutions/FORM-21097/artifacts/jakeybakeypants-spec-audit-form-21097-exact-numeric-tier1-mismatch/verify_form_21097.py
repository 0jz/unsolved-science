from fractions import Fraction
import math


def audit_spec_structure() -> dict:
    spec = {
        "id": "FORM-21097",
        "title": "On an open problem of Feng Qi and Bai-Ni Guo",
        "subfield": "Analysis & PDEs",
        "statement": (
            "Peer-reviewed open frontier (2020, 0 citations) in Mathematics > "
            "Analysis & PDEs. Ready for anti-loophole formalization, "
            "benchmarking, or verifiable breakthroughs."
        ),
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-21097",
        "compute_runs_on": "contributor_local",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric "
            "verification with zero approximation, submitted via reproducible PR."
        ),
    }
    math_tokens = ["=", "<", ">", "\\le", "\\ge", "forall", "exists"]
    has_math_claim = any(tok in spec["statement"] for tok in math_tokens)
    has_disjunctive_escape = " or exact algebraic/numeric" in spec["criteria"].lower()
    is_pending_verifier = spec["verifier_repo"].startswith("verifiers/pending/")
    is_local_only = spec["compute_runs_on"] == "contributor_local"
    return {
        "statement_length": len(spec["statement"]),
        "has_math_claim": has_math_claim,
        "tier_adapter_mismatch": (
            spec["tier"] == "tier1_formal"
            and spec["adapter"] == "exact_numeric_verifier"
        ),
        "has_disjunctive_escape": has_disjunctive_escape,
        "is_pending_verifier": is_pending_verifier,
        "is_local_only": is_local_only,
    }


def demonstrate_exact_numeric_false_positive() -> dict:
    # False universal claim on (0, inf): f(x) >= 0, where
    # f(x) = 1 - 3 / (2 + 10**12 * (x**2 - 2)**2).
    # True value at x = sqrt(2) is -0.5 < 0, so the claim is FALSE.
    # Yet for any rational x = p/q with q <= 1000, |p**2 - 2*q**2| >= 1,
    # guaranteeing (x**2 - 2)**2 >= 10**-12 and f(x) >= 0 with zero rounding.
    scale = 10**12
    n_points = 10_000
    min_rational_val = None
    passed = 0
    for k in range(1, n_points + 1):
        x = Fraction(k, 1000)
        diff = x * x - 2
        val = Fraction(1, 1) - Fraction(3, 1) / (2 + scale * diff * diff)
        if val >= 0:
            passed += 1
        if min_rational_val is None or val < min_rational_val:
            min_rational_val = val

    exact_counterexample = -0.5
    return {
        "n_points": n_points,
        "passed": passed,
        "pass_rate": passed / n_points,
        "min_rational_val": float(min_rational_val),
        "exact_counterexample_at_sqrt2": exact_counterexample,
    }


def demonstrate_asymptotic_crossover() -> dict:
    # False universal claim on (0, inf): g(x) = 4 - ln(ln(x + e)) >= 0.
    # Passes finite numeric grids spanning [1, 10**20], yet diverges to -inf
    # once x > exp(exp(4)) - e (~5.15e23).
    test_points = [10**p for p in range(0, 21)]
    passed = 0
    min_tested = float("inf")
    for x in test_points:
        val = 4.0 - math.log(math.log(x + math.e))
        if val >= 0.0:
            passed += 1
        if val < min_tested:
            min_tested = val
    crossover_x = math.exp(math.exp(4.0))
    val_past_crossover = 4.0 - math.log(math.log(1e25 + math.e))
    return {
        "n_points": len(test_points),
        "passed": passed,
        "min_on_0_to_1e20": min_tested,
        "crossover_approx": crossover_x,
        "val_at_1e25": val_past_crossover,
    }


def demonstrate_float_cancellation_failure() -> dict:
    # True inequality on (0, inf): h(x) = (exp(x) - 1 - x) / x**2 - 0.5 > 0.
    # Standard IEEE-754 float64 evaluation violates "zero approximation"
    # and produces false negatives due to catastrophic cancellation.
    false_negatives = []
    for k in range(1, 17):
        x = 10.0 ** (-k)
        h_float = (math.exp(x) - 1.0 - x) / (x * x) - 0.5
        if h_float <= 0.0:
            false_negatives.append((x, h_float))
    return {
        "tested_exponents": 16,
        "false_negative_count": len(false_negatives),
        "worst_x": false_negatives[-1][0],
        "worst_float64_val": false_negatives[-1][1],
    }


def main() -> None:
    spec_audit = audit_spec_structure()
    rational_exploit = demonstrate_exact_numeric_false_positive()
    asymptotic_exploit = demonstrate_asymptotic_crossover()
    cancellation = demonstrate_float_cancellation_failure()

    print("=== FORM-21097 Specification Audit ===")
    for k, v in spec_audit.items():
        print(f"  {k}: {v}")

    print("\n=== Loophole 1: Exact Rational Grid Passes False Universal Claim ===")
    print(
        f"  Exact Fraction points tested in (0, 10]: {rational_exploit['n_points']} "
        f"(pass_rate={rational_exploit['pass_rate']:.1%})"
    )
    print(f"  Min exact grid value: {rational_exploit['min_rational_val']:.8f}")
    print(
        f"  True counterexample at x=sqrt(2): "
        f"{rational_exploit['exact_counterexample_at_sqrt2']:.4f}"
    )

    print("\n=== Loophole 2: Finite Domain Passes Asymptotically False Claim ===")
    print(
        f"  Points in [1, 1e20] passed: {asymptotic_exploit['passed']}/"
        f"{asymptotic_exploit['n_points']} "
        f"(min={asymptotic_exploit['min_on_0_to_1e20']:.4f})"
    )
    print(
        f"  Crossover scale: x ~ {asymptotic_exploit['crossover_approx']:.3e}, "
        f"g(1e25) = {asymptotic_exploit['val_at_1e25']:.4f} < 0"
    )

    print("\n=== Loophole 3: IEEE-754 Cancellation Fails True Inequality ===")
    print(
        f"  False negatives on true h(x) > 0 for x=10^-k (k=1 to 16): "
        f"{cancellation['false_negative_count']}/{cancellation['tested_exponents']}"
    )
    print(
        f"  At x={cancellation['worst_x']:.0e}, float64 gives "
        f"{cancellation['worst_float64_val']:.3e} (true value > 0)"
    )


if __name__ == "__main__":
    main()

import math
from fractions import Fraction

SPEC = {
    "id": "FORM-20799",
    "title": "On the open problem OQ. 354",
    "domain": "Formal Sciences",
    "field": "Mathematics",
    "subfield": "Geometry & Topology",
    "statement": (
        "Peer-reviewed open frontier (2000, 1 citations) in Mathematics > "
        "Geometry & Topology. Ready for anti-loophole formalization, "
        "benchmarking, or verifiable breakthroughs."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-20799",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric "
            "verification with zero approximation, submitted via reproducible PR."
        ),
        "compute_runs_on": "contributor_local",
    },
}


def audit_spec_completeness(spec: dict) -> dict:
    stmt = spec["statement"]
    math_tokens = ["=", "<", ">", "forall", "exists", "let ", "prove ", "theorem"]
    token_hits = sum(1 for tok in math_tokens if tok in stmt.lower())
    is_pending = "pending" in spec["verification"]["verifier_repo"].lower()
    is_local = spec["verification"]["compute_runs_on"] == "contributor_local"
    has_or_bypass = " or " in spec["verification"]["criteria"].lower()
    return {
        "statement_chars": len(stmt),
        "math_predicate_hits": token_hits,
        "verifier_pending": is_pending,
        "local_untrusted_compute": is_local,
        "criteria_allows_numeric_bypass": has_or_bypass,
    }


def demo_finite_prefix_soundness_gap() -> dict:
    exact_matches = 0
    for n in range(1, 6):
        claimed = 2 ** (n - 1)
        actual = math.comb(n, 4) + math.comb(n, 2) + 1
        if Fraction(claimed - actual) == Fraction(0):
            exact_matches += 1

    n_fail = 6
    claimed_6 = 2 ** (n_fail - 1)
    actual_6 = math.comb(n_fail, 4) + math.comb(n_fail, 2) + 1

    n_far = 20
    claimed_20 = 2 ** (n_far - 1)
    actual_20 = math.comb(n_far, 4) + math.comb(n_far, 2) + 1
    rel_err_20_pct = (abs(claimed_20 - actual_20) / actual_20) * 100.0

    def is_prime(k: int) -> bool:
        if k < 2:
            return False
        for d in range(2, math.isqrt(k) + 1):
            if k % d == 0:
                return False
        return True

    prime_prefix_passes = sum(1 for n in range(40) if is_prime(n * n + n + 41))
    val_40 = 40 * 40 + 40 + 41
    return {
        "moser_prefix_pass_rate": exact_matches / 5.0,
        "moser_n6_claimed": claimed_6,
        "moser_n6_actual": actual_6,
        "moser_n20_rel_err_pct": rel_err_20_pct,
        "euler_poly_prefix_pass_rate": prime_prefix_passes / 40.0,
        "euler_poly_n40_val": val_40,
        "euler_poly_n40_is_prime": is_prime(val_40),
    }


def demo_rational_vs_real_geometry_gap() -> dict:
    rationals = sorted(
        {Fraction(p, q) for q in range(1, 11) for p in range(-10, 11)}
    )
    tested = 0
    counterexamples_found = 0
    min_residual = None
    for x in rationals:
        x2 = x * x
        for y in rationals:
            if x == 0 and y == 0:
                continue
            tested += 1
            res = abs(x2 - 2 * y * y)
            if res == 0:
                counterexamples_found += 1
            elif min_residual is None or res < min_residual:
                min_residual = res

    ax, ay = 10**9, 10**9 + 1
    bx, by = 10**9 + 1, 10**9 + 2
    exact_det = ax * by - ay * bx
    float_det = float(ax) * float(by) - float(ay) * float(bx)
    return {
        "rational_pairs_tested": tested,
        "rational_counterexamples": counterexamples_found,
        "min_exact_residual": str(min_residual),
        "exact_orientation_det": exact_det,
        "float64_orientation_det": float_det,
    }


def main() -> None:
    spec_audit = audit_spec_completeness(SPEC)
    finite_gap = demo_finite_prefix_soundness_gap()
    geom_gap = demo_rational_vs_real_geometry_gap()

    print("=== FORM-20799 Specification Audit Proof ===")
    print(f"Statement length (chars): {spec_audit['statement_chars']}")
    print(f"Math predicate hits in statement: {spec_audit['math_predicate_hits']}")
    print(f"Verifier pending: {spec_audit['verifier_pending']}")
    print(f"Local untrusted compute: {spec_audit['local_untrusted_compute']}")
    print(f"Criteria numeric bypass ('or'): {spec_audit['criteria_allows_numeric_bypass']}")
    print()
    print("--- Exploit 1: Finite exact numeric verification passes false universal claims ---")
    print(
        f"Moser circle 2^(n-1) exact pass on n=1 to 5: "
        f"{finite_gap['moser_prefix_pass_rate'] * 100:.1f}% (0 exact error)"
    )
    print(
        f"Fails at n=6: claimed={finite_gap['moser_n6_claimed']}, "
        f"actual={finite_gap['moser_n6_actual']}; "
        f"n=20 error={finite_gap['moser_n20_rel_err_pct']:.2f}%"
    )
    print(
        f"Euler n^2+n+41 prime exact pass on n=0 to 39: "
        f"{finite_gap['euler_poly_prefix_pass_rate'] * 100:.1f}%"
    )
    print(
        f"Fails at n=40: value={finite_gap['euler_poly_n40_val']} "
        f"(is_prime={finite_gap['euler_poly_n40_is_prime']})"
    )
    print()
    print("--- Exploit 2: Exact rational sampling & float64 cancellation in Geometry ---")
    print(
        f"Exact Q^2 test of x^2 - 2*y^2 != 0: tested={geom_gap['rational_pairs_tested']} "
        f"pairs, counterexamples={geom_gap['rational_counterexamples']}, "
        f"min_residual={geom_gap['min_exact_residual']} (false on R^2 locus x=sqrt(2)*y)"
    )
    print(
        f"2D orientation det at scale 10^9: exact={geom_gap['exact_orientation_det']}, "
        f"float64={geom_gap['float64_orientation_det']} (spurious collinearity)"
    )


if __name__ == "__main__":
    main()

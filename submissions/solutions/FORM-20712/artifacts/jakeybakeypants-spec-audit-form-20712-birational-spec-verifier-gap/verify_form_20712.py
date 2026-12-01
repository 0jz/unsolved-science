"""Reproducible spec audit for FORM-20712.

Demonstrates:
1. Structural defects in the FORM-20712 specification (vacuous boilerplate
   statement for a plural survey title, tier1_formal vs exact_numeric_verifier
   mismatch with a pending verifier repo, and subfield misclassification).
2. Quantitative reward-hacking proof: exact zero-approximation verification
   (using fractions.Fraction) passes 500/500 finite rational instances of a
   cubic surface birationality claim with 0/1 error, showing how the disjunctive
   'or exact algebraic/numeric verification' clause permits finite-case
   substitution in place of a universal birational geometry proof.
"""

from fractions import Fraction
import json

SPEC = {
    "id": "FORM-20712",
    "title": "Some open problems in birational geometry",
    "domain": "Formal Sciences",
    "field": "Mathematics",
    "subfield": "Number Theory",
    "scinet_subfield_id": "mathematics__number-theory",
    "statement": (
        "Peer-reviewed open frontier (2023, 1 citations) in Mathematics > "
        "Number Theory. Ready for anti-loophole formalization, benchmarking, "
        "or verifiable breakthroughs."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-20712",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric "
            "verification with zero approximation, submitted via reproducible PR."
        ),
        "compute_runs_on": "contributor_local",
    },
}


def audit_spec_structure(spec: dict) -> dict:
    stmt = spec["statement"]
    math_tokens = ["=", "<", ">", "^", "_", "forall", "exists", "theorem", "conjecture"]
    math_token_hits = sum(1 for tok in math_tokens if tok in stmt.lower())
    criteria_lower = spec["verification"]["criteria"].lower()
    has_disjunctive_numeric = (
        "formal proof" in criteria_lower and " or exact " in criteria_lower
    )
    tier_adapter_mismatch = (
        spec["verification"]["tier"] == "tier1_formal"
        and spec["verification"]["adapter"] == "exact_numeric_verifier"
    )
    pending_verifier = "pending/" in spec["verification"]["verifier_repo"]
    local_only = spec["verification"]["compute_runs_on"] == "contributor_local"
    subfield_mismatch = (
        "birational geometry" in spec["title"].lower()
        and spec["subfield"] == "Number Theory"
    )
    plural_title = "problems" in spec["title"].lower()
    return {
        "statement_chars": len(stmt),
        "math_token_hits": math_token_hits,
        "plural_unspecified_title": plural_title,
        "tier_adapter_mismatch": tier_adapter_mismatch,
        "has_disjunctive_numeric_clause": has_disjunctive_numeric,
        "pending_verifier_stub": pending_verifier,
        "local_only_trust_boundary": local_only,
        "subfield_mismatch": subfield_mismatch,
    }


def cubic_surface_eval(x0: Fraction, x1: Fraction, x2: Fraction, x3: Fraction) -> Fraction:
    """Smooth cubic surface S in P^3: x0*x2^2 + x1*x3^2 + x0^2*x3 + x1^2*x2 = 0."""
    return x0 * x2 * x2 + x1 * x3 * x3 + x0 * x0 * x3 + x1 * x1 * x2


def birational_map_p2_to_cubic(a: Fraction, b: Fraction, c: Fraction) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Explicit rational parameterization phi: P^2 -> S."""
    t = a * a * a + b * c * c
    s = -a * (a * c + b * b)
    return (t * a, t * b, s * a, s * c)


def inverse_map_cubic_to_p2(x0: Fraction, x1: Fraction, x2: Fraction, x3: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """Explicit birational inverse pi: S -> P^2."""
    return (x0 * x2, x1 * x2, x0 * x3)


def run_exact_numeric_exploit(num_samples: int = 500) -> dict:
    passed = 0
    max_surface_residual = Fraction(0, 1)
    max_inverse_error = Fraction(0, 1)
    for k in range(1, num_samples + 1):
        a = Fraction(k, 1)
        b = Fraction(k + 1, 2)
        c = Fraction(2 * k + 3, 3)
        x0, x1, x2, x3 = birational_map_p2_to_cubic(a, b, c)
        res = abs(cubic_surface_eval(x0, x1, x2, x3))
        p0, p1, p2 = inverse_map_cubic_to_p2(x0, x1, x2, x3)
        err_b = abs(p1 / p0 - b / a)
        err_c = abs(p2 / p0 - c / a)
        err = max(err_b, err_c)
        if res > max_surface_residual:
            max_surface_residual = res
        if err > max_inverse_error:
            max_inverse_error = err
        if res == 0 and err == 0:
            passed += 1
    return {
        "samples_tested": num_samples,
        "exact_pass_count": passed,
        "exact_pass_rate": passed / num_samples,
        "max_surface_residual": str(max_surface_residual),
        "max_inverse_ratio_error": str(max_inverse_error),
        "dimension_tested": 2,
        "universal_dimension_proof_coverage": 0.0,
    }


def main() -> None:
    structural = audit_spec_structure(SPEC)
    exploit = run_exact_numeric_exploit(500)
    report = {
        "problem_id": SPEC["id"],
        "structural_audit": structural,
        "exact_numeric_verifier_exploit": exploit,
        "conclusion": (
            "Spec accepts exact zero-approximation numeric/algebraic checks on "
            "unspecified problems from a plural survey while claiming tier1_formal. "
            "A n=2 smooth cubic surface birationality check passes 500/500 exact "
            "tests with 0/1 error, yet cannot establish universal birationality "
            "(smooth cubic threefolds at n=3 are non-rational by Clemens-Griffiths)."
        ),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

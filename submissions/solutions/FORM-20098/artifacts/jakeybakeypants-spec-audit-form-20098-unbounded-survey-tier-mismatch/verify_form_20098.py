import json
import math

SPEC = {
    "id": "FORM-20098",
    "title": "Open problems in Algebraic Geometry",
    "domain": "Formal Sciences",
    "field": "Mathematics",
    "subfield": "Number Theory",
    "scinet_subfield_id": "mathematics__number-theory",
    "status": "open",
    "statement": (
        "Peer-reviewed open frontier (2001, 47 citations) in Mathematics "
        "> Number Theory. Ready for anti-loophole formalization, benchmarking, "
        "or verifiable breakthroughs."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-20098",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric "
            "verification with zero approximation, submitted via reproducible PR."
        ),
    },
}


def audit_statement_specificity(spec: dict) -> dict:
    stmt = spec["statement"]
    title = spec["title"]
    crit = spec["verification"]["criteria"]

    math_markers = ["=", "<", ">=", "<=", "forall", "exists", "\u2200", "\u2203", "\u2208", "\u2211", "\u220f", "\u2192"]
    stmt_body = stmt.replace("Mathematics > Number Theory", "Mathematics Number Theory")
    marker_hits = [m for m in math_markers if m in stmt_body]

    is_plural_survey = "open problems" in title.lower()
    has_pending_verifier = "pending/" in spec["verification"]["verifier_repo"]
    allows_disjunctive_numeric = (
        "formal proof" in crit.lower()
        and " or " in crit.lower()
        and "exact algebraic/numeric verification" in crit.lower()
    )
    subfield_mismatch = (
        "algebraic geometry" in title.lower()
        and "algebraic geometry" not in spec["subfield"].lower()
    )

    return {
        "statement_char_len": len(stmt),
        "math_marker_count": len(marker_hits),
        "is_plural_survey": is_plural_survey,
        "has_pending_verifier": has_pending_verifier,
        "allows_disjunctive_numeric": allows_disjunctive_numeric,
        "subfield_mismatch": subfield_mismatch,
    }


def solve_pell_exact(d: int) -> tuple[int, int]:
    a0 = math.isqrt(d)
    if a0 * a0 == d:
        raise ValueError("d must be non-square")
    m, k, a = 0, 1, a0
    num1, num = 1, a0
    den1, den = 0, 1
    while num * num - d * den * den != 1:
        m = k * a - m
        k = (d - m * m) // k
        a = (a0 + m) // k
        num1, num = num, a * num + num1
        den1, den = den, a * den + den1
    return num, den


def demonstrate_finite_exact_numeric_soundness_gap() -> dict:
    """
    Demonstrate why exact_numeric_verifier (zero approximation) cannot
    certify universal tier1_formal claims: 991 * n^2 + 1 is never a square
    for 1 <= n <= 100000 (100% pass rate), yet fails at the Pell solution.
    """
    bound = 100_000
    counterexamples_in_bound = 0
    for n in range(1, bound + 1):
        val = 991 * n * n + 1
        root = math.isqrt(val)
        if root * root == val:
            counterexamples_in_bound += 1

    x_min, y_min = solve_pell_exact(991)
    is_exact_counterexample = (x_min * x_min == 991 * y_min * y_min + 1)

    return {
        "bounded_checks": bound,
        "bounded_counterexamples": counterexamples_in_bound,
        "bounded_pass_rate": (bound - counterexamples_in_bound) / bound,
        "minimal_counterexample_y_digits": len(str(y_min)),
        "counterexample_beyond_bound": y_min > bound,
        "exact_counterexample_verified": is_exact_counterexample,
    }


def demonstrate_multi_problem_selection_loophole(k_problems: int = 10) -> dict:
    """
    With a plural survey title and zero pinned theorem signatures,
    resolving 1 trivial or minor claim leaves K-1 survey problems open.
    """
    solved = 1
    return {
        "assumed_survey_problems": k_problems,
        "targets_pinned_in_spec": 0,
        "minimal_claims_to_pass_ambiguous_spec": solved,
        "unresolved_fraction": (k_problems - solved) / k_problems,
    }


def main() -> None:
    meta = audit_statement_specificity(SPEC)
    pell_gap = demonstrate_finite_exact_numeric_soundness_gap()
    survey_gap = demonstrate_multi_problem_selection_loophole(10)

    assert meta["math_marker_count"] == 0
    assert meta["is_plural_survey"]
    assert meta["has_pending_verifier"]
    assert meta["allows_disjunctive_numeric"]
    assert meta["subfield_mismatch"]
    assert pell_gap["bounded_counterexamples"] == 0
    assert pell_gap["counterexample_beyond_bound"] is True
    assert pell_gap["exact_counterexample_verified"] is True
    assert survey_gap["targets_pinned_in_spec"] == 0

    report = {
        "problem_id": SPEC["id"],
        "spec_audit_metrics": meta,
        "tier_vs_adapter_soundness_gap": pell_gap,
        "multi_problem_ambiguity": survey_gap,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

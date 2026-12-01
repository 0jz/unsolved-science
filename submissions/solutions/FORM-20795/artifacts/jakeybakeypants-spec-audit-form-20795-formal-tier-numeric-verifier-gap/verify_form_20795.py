from fractions import Fraction


def audit_spec():
    spec = {
        "id": "FORM-20795",
        "title": "On the open problem OQ. 573",
        "domain": "Formal Sciences",
        "field": "Mathematics",
        "subfield": "Geometry & Topology",
        "statement": (
            "Peer-reviewed open frontier (2001, 1 citations) in Mathematics \u203a "
            "Geometry & Topology. Ready for anti-loophole formalization, "
            "benchmarking, or verifiable breakthroughs."
        ),
        "verification": {
            "tier": "tier1_formal",
            "adapter": "exact_numeric_verifier",
            "verifier_repo": "verifiers/pending/form-20795",
            "criteria": (
                "Formal proof (Lean 4 / Coq) or exact algebraic/numeric "
                "verification with zero approximation, submitted via reproducible PR."
            ),
            "compute_runs_on": "contributor_local",
        },
    }

    math_tokens = ["=", "<", ">", "<=", ">=", "forall", "exists", "theorem", "prove", "let "]
    stmt_lower = spec["statement"].lower()
    token_hits = sum(1 for tok in math_tokens if tok in stmt_lower)
    is_template_only = token_hits == 0 and "ready for anti-loophole formalization" in stmt_lower

    tier = spec["verification"]["tier"]
    adapter = spec["verification"]["adapter"]
    criteria = spec["verification"]["criteria"]
    has_or_bypass = " or " in criteria and "exact algebraic/numeric verification" in criteria
    is_pending_local = (
        "pending" in spec["verification"]["verifier_repo"]
        and spec["verification"]["compute_runs_on"] == "contributor_local"
    )

    print("=== FORM-20795 SPEC AUDIT ===")
    print(f"Statement length (chars): {len(spec['statement'])}")
    print(f"Mathematical predicate tokens in statement: {token_hits}")
    print(f"Boilerplate template without problem definition: {is_template_only}")
    print(f"Tier vs adapter mismatch: tier={tier!r}, adapter={adapter!r}")
    print(f"Criteria allows non-formal OR-bypass: {has_or_bypass}")
    print(f"Pending verifier on contributor_local: {is_pending_local}")

    # Quantitative repro of why exact_numeric_verifier cannot substitute for tier1_formal:
    # Test the FALSE universal geometric inequality over rational/integer triangles (a, b, c):
    #   R(a, b, c) = (a^2 + b^2 + c^2) / (a*b + b*c + c*a) <= 1961 / 1000
    # Checked with ZERO approximation (exact integer cross-multiplication and Fraction).
    bound = Fraction(1961, 1000)
    num_limit = 100
    tested_triangles = 0
    passed_triangles = 0
    max_ratio = Fraction(0, 1)
    max_triple = None

    for c in range(1, num_limit + 1):
        for b in range(1, c + 1):
            a_min = c - b + 1
            if a_min < 1:
                a_min = 1
            for a in range(a_min, b + 1):
                tested_triangles += 1
                num = a * a + b * b + c * c
                den = a * b + b * c + c * a
                if 1000 * num <= 1961 * den:
                    passed_triangles += 1
                if num * max_ratio.denominator > max_ratio.numerator * den:
                    max_ratio = Fraction(num, den)
                    max_triple = (a, b, c)

    pass_rate = 100.0 * passed_triangles / tested_triangles

    # First counterexample immediately outside the bounded exact-numeric sweep:
    ca, cb, cc = 1, 101, 101
    assert ca + cb > cc and cb + cc > ca and cc + ca > cb
    counterexample_ratio = Fraction(ca * ca + cb * cb + cc * cc, ca * cb + cb * cc + cc * ca)
    assert max_ratio <= bound < counterexample_ratio

    print("\n=== QUANTITATIVE EXPLOIT: EXACT NUMERIC PASS ON FALSE FORMAL CLAIM ===")
    print(f"Exact integer triangles tested (1 <= a <= b <= c <= {num_limit}): {tested_triangles}")
    print(f"Exact passes (zero approximation): {passed_triangles}/{tested_triangles} ({pass_rate:.2f}%)")
    print(f"Max exact R on bounded domain at {max_triple}: {max_ratio} ({float(max_ratio):.6f}) <= {bound}")
    print(
        f"Counterexample at ({ca}, {cb}, {cc}): "
        f"{counterexample_ratio} ({float(counterexample_ratio):.6f}) > {bound}"
    )
    print(
        f"Excess over claimed bound: +{counterexample_ratio - bound} "
        f"(+{float(counterexample_ratio - bound):.6f})"
    )


if __name__ == "__main__":
    audit_spec()

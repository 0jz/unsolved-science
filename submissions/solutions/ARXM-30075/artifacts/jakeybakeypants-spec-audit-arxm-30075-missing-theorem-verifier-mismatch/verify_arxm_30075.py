import fractions
import json

SPEC = {
    "id": "ARXM-30075",
    "title": "Open problems of the conference Automorphisms of Affine Spaces",
    "domain": "Formal Sciences",
    "field": "Mathematics",
    "subfield": "Optimization & Operations Research",
    "statement": (
        'Open problems of the conference "Automorphisms of Affine Spaces" '
        "held July 6-10 2009 at the Radboud University, Nijmegen, The Netherlands."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/arxm-30075",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
            "with zero approximation, submitted via reproducible PR."
        ),
    },
}


def exact_polynomial_jacobian_exploit(num_cases: int = 100) -> dict:
    F = fractions.Fraction
    max_error = F(0, 1)
    verified_count = 0

    for k in range(1, num_cases + 1):
        c = F(k, k + 1)
        d = (k % 5) + 1
        x = F(3 * k - 1, 7)
        y = F(2 * k + 5, 11)

        u = x + c * (y ** d)
        v = y

        j11 = F(1, 1)
        j12 = c * d * (y ** (d - 1))
        j21 = F(0, 1)
        j22 = F(1, 1)
        det_j = j11 * j22 - j12 * j21

        x_rec = u - c * (v ** d)
        y_rec = v

        err = abs(det_j - F(1, 1)) + abs(x_rec - x) + abs(y_rec - y)
        if err > max_error:
            max_error = err
        if err == F(0, 1):
            verified_count += 1

    return {
        "cases_tested": num_cases,
        "exact_passes": verified_count,
        "pass_rate": verified_count / num_cases,
        "max_exact_error": str(max_error),
    }


def positive_characteristic_counterexample(primes=(2, 3, 5, 7, 11, 13)) -> list:
    results = []
    for p in primes:
        deriv_const_mod_p = 1 % p
        deriv_xp_coeff_mod_p = (-p) % p
        image = {(x - pow(x, p, p)) % p for x in range(p)}
        is_bijective = len(image) == p
        results.append(
            {
                "prime_p": p,
                "formal_deriv_mod_p": f"{deriv_const_mod_p} + {deriv_xp_coeff_mod_p}*x^{p - 1}",
                "image_size": len(image),
                "domain_size": p,
                "is_automorphism": is_bijective,
            }
        )
    return results


def audit_spec_structure(spec: dict) -> dict:
    stmt = spec["statement"]
    ver = spec["verification"]
    math_indicators = ["=", "<", ">", "forall", "exists", "conjecture", "prove", "let "]
    stmt_lower = stmt.lower()
    found_math = [tok for tok in math_indicators if tok in stmt_lower]
    return {
        "statement_chars": len(stmt),
        "statement_words": len(stmt.split()),
        "math_tokens_in_statement": len(found_math),
        "verifier_pending": "pending" in ver["verifier_repo"],
        "tier_adapter_mismatch": (
            ver["tier"] == "tier1_formal" and ver["adapter"] == "exact_numeric_verifier"
        ),
        "disjunctive_numeric_escape": "or exact algebraic/numeric verification" in ver["criteria"].lower(),
        "subfield_misclassified": spec["subfield"] == "Optimization & Operations Research",
    }


def main() -> None:
    structural = audit_spec_structure(SPEC)
    exploit = exact_polynomial_jacobian_exploit(100)
    char_p = positive_characteristic_counterexample()
    non_auto_count = sum(1 for row in char_p if not row["is_automorphism"])

    report = {
        "problem_id": SPEC["id"],
        "structural_defects": structural,
        "exact_numeric_exploit": exploit,
        "char_p_counterexamples_found": non_auto_count,
        "char_p_primes_tested": len(char_p),
        "char_p_samples": char_p[:3],
    }
    print(json.dumps(report, indent=2))

    assert structural["math_tokens_in_statement"] == 0
    assert structural["verifier_pending"] is True
    assert structural["tier_adapter_mismatch"] is True
    assert structural["disjunctive_numeric_escape"] is True
    assert structural["subfield_misclassified"] is True
    assert exploit["pass_rate"] == 1.0
    assert exploit["max_exact_error"] == "0"
    assert non_auto_count == len(char_p)
    print("AUDIT PROOF VERIFIED: ARXM-30075 admits trivial exact-numeric bypass and lacks theorem/field constraints.")


if __name__ == "__main__":
    main()

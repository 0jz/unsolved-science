import math
from fractions import Fraction

SPEC = {
    "id": "FORM-20671",
    "title": "On the open problem OQ. 532",
    "domain": "Formal Sciences",
    "field": "Mathematics",
    "subfield": "Geometry & Topology",
    "status": "open",
    "publication_year": 2001,
    "cited_by_count": 2,
    "statement": (
        "Peer-reviewed open frontier (2001, 2 citations) in Mathematics "
        "- Geometry & Topology. Ready for anti-loophole formalization, "
        "benchmarking, or verifiable breakthroughs."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-20671",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric "
            "verification with zero approximation, submitted via reproducible PR."
        ),
    },
    "sources": [
        {
            "label": "OpenAlex / DOI (2001, 2 citations)",
            "url": "https://openalex.org/W2049861256",
        }
    ],
}


def audit_statement_identifiability(spec: dict) -> dict:
    stmt = spec["statement"]
    math_symbols = ["=", "<", ">", "\\forall", "\\exists", "theorem", "lemma", "conjecture"]
    symbol_hits = sum(stmt.lower().count(sym) for sym in math_symbols)
    has_pending_verifier = spec["verification"]["verifier_repo"].startswith("verifiers/pending/")
    return {
        "statement_chars": len(stmt),
        "math_symbol_hits": symbol_hits,
        "has_pending_verifier": has_pending_verifier,
    }


def demonstrate_finite_exact_numeric_false_positive() -> dict:
    # Demonstrates why exact numeric verification cannot substitute for tier1_formal proof
    # on universally quantified claims.
    # Claim C: For all integers n >= 1, 991 * n^2 + 1 is not a perfect square.
    # Mathematically false (Pell equation x^2 - 991*y^2 = 1 has solutions with smallest y > 10^28),
    # yet exact integer verification over n = 1 to 50000 passes 100% with zero approximation.
    limit = 50000
    passed = 0
    for n in range(1, limit + 1):
        val = 991 * n * n + 1
        root = math.isqrt(val)
        if root * root != val:
            passed += 1
    pass_rate = passed / limit

    # Second exact-numeric exploit: an exact rational identity unrelated to OQ. 532
    # yields zero residual because the spec defines no target predicate or theorem signature.
    lhs = Fraction(1, 2) + Fraction(1, 3)
    rhs = Fraction(5, 6)
    residual = abs(lhs - rhs)
    return {
        "samples_checked": limit,
        "exact_pass_count": passed,
        "exact_pass_rate": pass_rate,
        "arbitrary_exact_residual": str(residual),
    }


def main() -> None:
    ident = audit_statement_identifiability(SPEC)
    assert ident["math_symbol_hits"] == 0, "Expected zero formal math operators in boilerplate statement"
    assert ident["has_pending_verifier"], "Verifier is unimplemented pending stub"

    tier = SPEC["verification"]["tier"]
    adapter = SPEC["verification"]["adapter"]
    criteria = SPEC["verification"]["criteria"]
    tier_adapter_mismatch = (tier == "tier1_formal") and (adapter == "exact_numeric_verifier")
    allows_numeric_fallback = "or exact algebraic/numeric verification" in criteria
    assert tier_adapter_mismatch and allows_numeric_fallback

    exploit = demonstrate_finite_exact_numeric_false_positive()
    assert exploit["exact_pass_rate"] == 1.0
    assert exploit["arbitrary_exact_residual"] == "0"

    print("FORM-20671 Spec Audit Quantitative Proof:")
    print(
        f"1. Unidentifiable statement: {ident['statement_chars']} chars, "
        f"{ident['math_symbol_hits']} math operators/quantifiers, "
        f"pending_verifier={ident['has_pending_verifier']}"
    )
    print(
        f"2. Tier/Adapter/Criteria mismatch: tier={tier!r} paired with "
        f"adapter={adapter!r} and numeric disjunction in criteria"
    )
    print(
        f"3. Exact-numeric quantifier loophole: {exploit['exact_pass_count']}/{exploit['samples_checked']} "
        f"({exploit['exact_pass_rate'] * 100:.1f}%) exact integer pass rate on a FALSE universal Pell claim"
    )
    print(
        f"4. Unconstrained exact-numeric payload: residual={exploit['arbitrary_exact_residual']} "
        "passes exact algebraic check without referencing OQ. 532"
    )


if __name__ == "__main__":
    main()

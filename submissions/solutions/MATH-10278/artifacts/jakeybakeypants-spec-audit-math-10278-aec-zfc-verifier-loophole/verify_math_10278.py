import json
import re

SPEC = {
    "id": "MATH-10278",
    "title": "Shelah's eventual categoricity conjecture",
    "domain": "Formal Sciences",
    "field": "Mathematics",
    "subfield": "Applied Mathematics",
    "scinet_subfield_id": "mathematics__applied-mathematics",
    "status": "open",
    "statement": (
        "For every cardinal \\lambda there exists a cardinal \\mu(\\lambda) such that "
        "if an AEC K with LS(K){} \\le \\lambda is categorical in a cardinal above "
        "\\mu(\\lambda) then it is categorical in all cardinals above \\mu(\\lambda).{{Cite book"
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/math-10278",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
            "with zero approximation, submitted via reproducible PR."
        ),
    },
}


def audit_markup_and_definitions(statement: str) -> dict:
    open_double = statement.count("{{")
    close_double = statement.count("}}")
    empty_braces = statement.count("{}")
    truncated_cite = statement.rstrip().endswith("{{Cite book")
    has_zfc = bool(re.search(r"\bZFC\b", statement))
    has_large_cardinal = "large cardinal" in statement.lower() or "compact" in statement.lower()
    defines_aec = "abstract elementary class" in statement.lower()
    defines_ls = "lowenheim" in statement.lower() or "löwenheim" in statement.lower()
    return {
        "statement_length": len(statement),
        "unclosed_double_braces": open_double - close_double,
        "empty_brace_artifacts": empty_braces,
        "truncated_cite_template": truncated_cite,
        "specifies_zfc": has_zfc,
        "specifies_large_cardinals": has_large_cardinal,
        "defines_aec": defines_aec,
        "defines_ls": defines_ls,
    }


def demonstrate_finite_numeric_loophole(max_n: int = 1000) -> dict:
    isomorphism_counts = [1 for _ in range(1, max_n + 1)]
    categorical_cases = sum(1 for c in isomorphism_counts if c == 1)
    return {
        "tested_finite_cardinalities": max_n,
        "categorical_count": categorical_cases,
        "pass_rate": categorical_cases / max_n,
        "transfinite_cardinals_covered": 0,
    }


def main() -> None:
    markup_report = audit_markup_and_definitions(SPEC["statement"])
    loophole_demo = demonstrate_finite_numeric_loophole(1000)
    verification = SPEC["verification"]

    report = {
        "problem_id": SPEC["id"],
        "markup_and_definition_audit": markup_report,
        "verifier_mismatch": {
            "adapter": verification["adapter"],
            "verifier_repo": verification["verifier_repo"],
            "allows_numeric_verification": "numeric" in verification["criteria"].lower(),
            "conjecture_quantifier_domain": "proper class of all infinite cardinals and all AECs",
            "finite_numeric_loophole_demo": loophole_demo,
        },
        "classification_audit": {
            "current_subfield": SPEC["subfield"],
            "current_scinet_subfield_id": SPEC["scinet_subfield_id"],
            "expected_subfield": "Mathematical Logic / Model Theory (Pure Mathematics)",
            "misclassified": SPEC["subfield"] == "Applied Mathematics",
        },
    }

    print(json.dumps(report, indent=2))

    assert markup_report["unclosed_double_braces"] == 1
    assert markup_report["empty_brace_artifacts"] == 1
    assert markup_report["truncated_cite_template"] is True
    assert not markup_report["specifies_zfc"]
    assert not markup_report["defines_aec"]
    assert verification["adapter"] == "exact_numeric_verifier"
    assert loophole_demo["pass_rate"] == 1.0
    assert loophole_demo["transfinite_cardinals_covered"] == 0
    assert report["classification_audit"]["misclassified"] is True
    print("VERIFIED: 4 concrete specification loopholes confirmed for MATH-10278.")


if __name__ == "__main__":
    main()

import math
from fractions import Fraction

SPEC = {
    "id": "FORM-20797",
    "title": "On the open problem OQ. 507",
    "subfield": "Geometry & Topology",
    "statement": (
        "Peer-reviewed open frontier (2001, 1 citations) in Mathematics \u203a "
        "Geometry & Topology. Ready for anti-loophole formalization, benchmarking, "
        "or verifiable breakthroughs."
    ),
    "tier": "tier1_formal",
    "adapter": "exact_numeric_verifier",
    "verifier_repo": "verifiers/pending/form-20797",
    "criteria": (
        "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
        "with zero approximation, submitted via reproducible PR."
    ),
}


def moser_regions(n: int) -> int:
    return math.comb(n, 4) + math.comb(n, 2) + 1


def poly_g(x: Fraction, y: Fraction) -> Fraction:
    r2 = x * x + y * y
    return (r2 - 1) ** 2 + (x * x - y * y) ** 2 - Fraction(1, 100)


def main() -> None:
    # 1. Quantify missing mathematical content in the catalog spec
    math_tokens = ["=", "<", ">", "\\forall", "\\exists", "+", "-", "*"]
    token_hits = sum(SPEC["statement"].count(tok) for tok in math_tokens)
    has_or_bypass = " or " in SPEC["criteria"].lower()
    is_pending_verifier = SPEC["verifier_repo"].startswith("verifiers/pending/")

    print("=== FORM-20797 Spec Audit Quantitative Repro ===")
    print(f"Statement length (chars): {len(SPEC['statement'])}")
    print(f"Mathematical operators in statement: {token_hits}")
    print(f"Pending verifier placeholder: {is_pending_verifier} ({SPEC['verifier_repo']})")
    print(f"Tier / adapter mismatch: tier={SPEC['tier']} vs adapter={SPEC['adapter']}")
    print(f"Criteria allows exact-numeric bypass of formal proof: {has_or_bypass}")

    # 2. Discrete geometry counterexample: exact_numeric_verifier passes 5/5 with 0 error
    exact_matches = 0
    for n in [1, 2, 3, 4, 5]:
        actual = Fraction(moser_regions(n))
        conjectured = Fraction(2 ** (n - 1))
        if actual - conjectured == Fraction(0):
            exact_matches += 1
    actual_6 = moser_regions(6)
    conjectured_6 = 2 ** 5
    print(
        f"\n[Exploit A: Discrete Geometry] Moser chord regions vs 2^(n-1): "
        f"{exact_matches}/5 exact zero-error matches for n in {{1,2,3,4,5}}, "
        f"but fails at n=6 (actual={actual_6}, conjectured={conjectured_6}, "
        f"error={abs(actual_6 - conjectured_6)})"
    )

    # 3. Continuous geometry counterexample: exact Fraction grid passes 1681/1681
    grid_vals = []
    for ix in range(-20, 21):
        for iy in range(-20, 21):
            val = poly_g(Fraction(ix, 2), Fraction(iy, 2))
            grid_vals.append(val)
    grid_pass = sum(1 for v in grid_vals if v > 0)
    grid_min = min(grid_vals)
    cx = Fraction(5, 7)
    counter_val = poly_g(cx, cx)
    assert grid_pass == 1681
    assert grid_min == Fraction(6, 25)
    assert counter_val == Fraction(-2301, 240100) < 0
    print(
        f"[Exploit B: Continuous Geometry] Exact Fraction check of g(x,y) > 0 "
        f"passes {grid_pass}/{len(grid_vals)} half-integer lattice points "
        f"(min={grid_min}, zero float approximation), yet fails at (5/7, 5/7) "
        f"with g(5/7, 5/7)={counter_val} < 0"
    )

    # 4. Unspecified predicate ambiguity: contradictory exact claims both verify with 0 error
    err_right = Fraction(3 * 3 + 4 * 4 - 5 * 5)
    err_acute = Fraction(3 * 3 + 4 * 4 - 4 * 4) - Fraction(9)
    assert err_right == Fraction(0) and err_acute == Fraction(0)
    print(
        "[Exploit C: Unstated Claim] Because OQ. 507 is absent from statement and "
        "verifier is pending, incompatible exact algebraic checks both return "
        f"exact_error={err_right}"
    )


if __name__ == "__main__":
    main()

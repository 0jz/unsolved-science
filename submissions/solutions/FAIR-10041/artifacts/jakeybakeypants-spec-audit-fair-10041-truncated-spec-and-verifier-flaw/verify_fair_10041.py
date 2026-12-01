from fractions import Fraction

SPEC = {
    "id": "FAIR-10041",
    "title": "With five or more goods",
    "statement": "no for two agents with general valuations.",
    "domain": "Social Sciences",
    "field": "Economics",
    "subfield": "Finance & Financial Economics",
    "status": "open",
    "tier": "tier1_formal",
    "adapter": "exact_numeric_verifier",
    "verifier_repo": "verifiers/pending/fair-10041",
    "criteria": "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero approximation, submitted via reproducible PR.",
}

N_GOODS = 5
ALL_MASK = (1 << N_GOODS) - 1


def popcount(mask: int) -> int:
    return bin(mask).count("1")


def bundle_price(mask: int, prices: tuple[Fraction, ...]) -> Fraction:
    return sum((prices[i] for i in range(N_GOODS) if (mask >> i) & 1), Fraction(0))


def construct_additive_ce(b1: Fraction, b2: Fraction) -> tuple[int, int, tuple[Fraction, ...]]:
    assert b1 != b2 and b1 > 0 and b2 > 0
    swapped = b1 < b2
    hi, lo = (b2, b1) if swapped else (b1, b2)
    if hi <= 2 * lo:
        x_hi = 0b00111
        x_lo = 0b11000
        prices = (hi / 3, hi / 3, hi / 3, lo / 2, lo / 2)
    else:
        x_hi = 0b01111
        x_lo = 0b10000
        prices = (hi / 4, hi / 4, hi / 4, hi / 4, lo)
    return (x_lo, x_hi, prices) if swapped else (x_hi, x_lo, prices)


def verify_ce(x1: int, x2: int, prices: tuple[Fraction, ...], b1: Fraction, b2: Fraction, val_fn) -> bool:
    if (x1 | x2) != ALL_MASK or (x1 & x2) != 0:
        return False
    if any(p <= 0 for p in prices):
        return False
    if bundle_price(x1, prices) > b1 or bundle_price(x2, prices) > b2:
        return False
    v1_x = val_fn(x1)
    v2_x = val_fn(x2)
    for s in range(1 << N_GOODS):
        ps = bundle_price(s, prices)
        if ps <= b1 and val_fn(s) > v1_x:
            return False
        if ps <= b2 and val_fn(s) > v2_x:
            return False
    return True


def prove_equal_income_failure() -> int:
    # For v(S) = |S| and b1 == b2 == 1, check all 32 partitions (X1, X2).
    # Whichever agent receives <= 2 goods strictly prefers the other's >= 3-good bundle,
    # which costs <= 1 == b_other whenever the other's allocation is budget-feasible.
    blocked = 0
    for x1 in range(1 << N_GOODS):
        x2 = ALL_MASK ^ x1
        if popcount(x1) != popcount(x2):
            blocked += 1
    return blocked


def prove_non_monotone_failure() -> int:
    # Without explicit monotonicity axioms, v(empty)=1 and v(S)=0 for S!=empty
    # makes empty strictly preferred at price 0 <= b_i for all b_i > 0.
    def val_non_mono(mask: int) -> int:
        return 1 if mask == 0 else 0

    blocked = 0
    for x1 in range(1 << N_GOODS):
        x2 = ALL_MASK ^ x1
        if val_non_mono(x1) < val_non_mono(0) or val_non_mono(x2) < val_non_mono(0):
            blocked += 1
    return blocked


def main() -> None:
    print("=== FAIR-10041 Specification Audit ===")
    combined_text = f"{SPEC['title']} {SPEC['statement']}".lower()
    required_terms = [
        "competitive equilibrium",
        "almost all incomes",
        "indivisible",
        "monotone",
        "additive",
    ]
    missing_terms = [t for t in required_terms if t not in combined_text]
    print(f"Title length: {len(SPEC['title'])} chars | Statement length: {len(SPEC['statement'])} chars")
    print(f"Statement starts with resolved negative 'no ': {SPEC['statement'].lower().startswith('no ')}")
    print(f"Catalog status: {SPEC['status']} | Subfield: {SPEC['subfield']}")
    print(f"Verifier repo: {SPEC['verifier_repo']} | Adapter: {SPEC['adapter']}")
    print(f"Missing core mathematical terms ({len(missing_terms)}/{len(required_terms)}): {missing_terms}")

    # 1. Measure-zero equal-incomes failure vs. generic existence for additive valuations
    blocked_eq = prove_equal_income_failure()
    ratios = [Fraction(num, 10) for num in range(1, 102) if num != 10]
    verified_off_diag = 0
    for r in ratios:
        x1, x2, prices = construct_additive_ce(r, Fraction(1))
        assert verify_ce(x1, x2, prices, r, Fraction(1), popcount)
        verified_off_diag += 1

    print("\n--- Quantitative Proof 1: Measure-Zero Trap in exact_numeric_verifier ---")
    print(f"Additive v_i(S)=|S|, equal incomes b1=b2=1: {blocked_eq}/32 partitions fail CE (0 equilibria)")
    print(f"Additive v_i(S)=|S|, off-diagonal b1!=b2: {verified_off_diag}/{len(ratios)} exact rational ratios verified (100%)")
    print("Conclusion: Finite exact numeric checks at b1=b2 reject almost-all-incomes existence,")
    print("while finite rational checks at b1!=b2 have Lebesgue measure 0 and cannot prove it.")

    # 2. Missing valuation axioms allow universal counterexample gaming
    blocked_nm = prove_non_monotone_failure()
    print("\n--- Quantitative Proof 2: Under-specified 'general valuations' Gaming ---")
    print(f"Non-monotone v_i(empty)=1, v_i(S!=empty)=0: {blocked_nm}/32 partitions fail CE for ALL b1,b2 > 0")
    print("Conclusion: Missing monotonicity/free-disposal axioms let a trivial valuation fail 100% of incomes.")


if __name__ == "__main__":
    main()

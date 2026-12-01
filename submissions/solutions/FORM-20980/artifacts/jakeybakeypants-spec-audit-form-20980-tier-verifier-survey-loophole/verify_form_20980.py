import math
from fractions import Fraction


SPEC = {
    "id": "FORM-20980",
    "title": "Some open problems in effective birational geometry",
    "subfield": "Number Theory",
    "scinet_subfield_id": "mathematics__number-theory",
    "statement": (
        "Peer-reviewed open frontier (2026, 0 citations) in Mathematics > Number Theory. "
        "Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs."
    ),
    "tier": "tier1_formal",
    "adapter": "exact_numeric_verifier",
    "verifier_repo": "verifiers/pending/form-20980",
    "criteria": (
        "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
        "with zero approximation, submitted via reproducible PR."
    ),
}


def hilbert_coeffs(weights: tuple[int, ...], degree: int | None, max_m: int) -> list[int]:
    """Exact integer coefficients of (1 - t^degree) / prod(1 - t^w) up to t^max_m."""
    coeffs = [0] * (max_m + 1)
    coeffs[0] = 1
    for w in weights:
        for m in range(w, max_m + 1):
            coeffs[m] += coeffs[m - w]
    if degree is not None:
        out = coeffs[:]
        for m in range(degree, max_m + 1):
            out[m] -= coeffs[m - degree]
        return out
    return coeffs


def canonical_volume(weights: tuple[int, ...], degree: int) -> Fraction:
    """Exact rational canonical volume K_X^dim for K_X = O_X(degree - sum(weights))."""
    k = degree - sum(weights)
    dim = len(weights) - 2
    denom = 1
    for w in weights:
        denom *= w
    return Fraction(degree * (k ** dim), denom)


def pairwise_coprime(weights: tuple[int, ...]) -> bool:
    for i in range(len(weights)):
        for j in range(i + 1, len(weights)):
            if math.gcd(weights[i], weights[j]) != 1:
                return False
    return True


def main() -> None:
    print("=== FORM-20980 Spec Audit Quantitative Proof ===")
    print(f"1. Metadata/Domain Audit:")
    print(f"   - Title: {SPEC['title']!r} (plural survey, not a single problem)")
    print(f"   - Catalog Subfield: {SPEC['subfield']} ({SPEC['scinet_subfield_id']}) vs. Algebraic Geometry")
    print(f"   - Tier/Adapter/Repo: {SPEC['tier']} / {SPEC['adapter']} / {SPEC['verifier_repo']}")
    print(f"   - Statement length: {len(SPEC['statement'])} chars (zero math symbols/quantifiers)")

    # 2. Finite-Instance Exactness Loophole:
    # Because criteria allow 'exact algebraic/numeric verification with zero approximation'
    # via exact_numeric_verifier instead of Lean 4 / Coq, a solver can validate a candidate
    # effective pluricanonical bound (e.g., m_0 = 5) with 0 approximation error on smooth
    # 2D varieties, while failing on MMP terminal/klt varieties omitted by missing quantifiers.

    smooth_cases = [
        ("Quintic surface X_5 in P^3", (1, 1, 1, 1), 5, 1),
        ("Horikawa surface X_10 in P(1,1,2,5)", (1, 1, 2, 5), 10, 5),
    ]
    candidate_bound = 5
    print("\n2. Bounded Smooth 2D Suite (exact_numeric_verifier passes with 0 error):")
    for name, weights, deg, exact_m_bir in smooth_cases:
        vol = canonical_volume(weights, deg)
        k_index = deg - sum(weights)
        ok = exact_m_bir <= candidate_bound
        err = Fraction(0, 1)
        print(f"   - {name}: K_X=O({k_index}), K^2={vol}, m_bir={exact_m_bir} <= {candidate_bound} -> pass={ok}, exact_err={err}")

    # Counterexample A: Well-formed quasismooth klt surface X_56 in P(1, 11, 15, 28)
    # F = x0^56 + x1^5*x0 + x2^3*x1 + x3^2 = 0 has K_X = O_X(1) and isolated klt cyclic
    # quotient singularities at P1 (1/11(4,6)) and P2 (1/15(1,13)).
    w_surf = (1, 11, 15, 28)
    d_surf = 56
    assert pairwise_coprime(w_surf)
    vol_surf = canonical_volume(w_surf, d_surf)
    base_surf = hilbert_coeffs((1, 11, 15), None, 28)
    x3_counts_surf = [0 if m < 28 else base_surf[m - 28] for m in range(1, 29)]
    non_bir_upto = max(m for m, c in enumerate(x3_counts_surf, start=1) if c == 0)

    # Counterexample B: Iano-Fletcher terminal 3-fold X_46 in P(4, 5, 6, 7, 23)
    w_3fold = (4, 5, 6, 7, 23)
    d_3fold = 46
    vol_3fold = canonical_volume(w_3fold, d_3fold)
    pm_3fold = hilbert_coeffs(w_3fold, d_3fold, 27)
    base_3fold = hilbert_coeffs((4, 5, 6, 7), None, 27)
    x4_counts_3fold = {m: (0 if m < 23 else base_3fold[m - 23]) for m in range(1, 28)}
    non_bir_ms_3fold = [m for m in range(1, 27) if x4_counts_3fold[m] == 0]
    vanishing_pg = [m for m in (1, 2, 3) if pm_3fold[m] == 0]

    print("\n3. Unconstrained MMP Counterexamples (exact rational/Hilbert verification):")
    print(f"   - 2D klt X_56 in P(1,11,15,28): K_X=O(1), K^2={vol_surf} (exact)")
    print(f"     x3-sections for 1 <= m <= 27: {x3_counts_surf[:27]} (all 0)")
    print(f"     |m K_X| is >=2-to-1 (non-birational) for all m <= {non_bir_upto} (violates m<=5 by {Fraction(non_bir_upto + 1, candidate_bound)}x)")
    print(f"   - 3D terminal X_46 in P(4,5,6,7,23): K_X=O(1), K^3={vol_3fold} (exact)")
    print(f"     Plurigenera P_1, P_2, P_3 = {[pm_3fold[m] for m in (1, 2, 3)]} (all 0 for m in {vanishing_pg})")
    print(f"     x4-sections = 0 for m in {non_bir_ms_3fold} (25 of first 26 multiples non-birational; max failing m={max(non_bir_ms_3fold)})")
    print("\nCONCLUSION: Without a target theorem, domain fix, explicit dimension/singularity quantifiers,")
    print("and removal of exact_numeric_verifier in favor of Lean4/Coq, FORM-20980 is unidentifiable and gameable.")


if __name__ == "__main__":
    main()

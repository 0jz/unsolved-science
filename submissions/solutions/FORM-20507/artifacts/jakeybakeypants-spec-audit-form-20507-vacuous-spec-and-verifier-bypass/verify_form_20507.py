import json
import math
from fractions import Fraction

SPEC = {
    "id": "FORM-20507",
    "title": "Further development of an open problem.",
    "domain": "Formal Sciences",
    "field": "Mathematics",
    "subfield": "Analysis & PDEs",
    "statement": (
        "Peer-reviewed open frontier (2008, 4 citations) in Mathematics > Analysis & PDEs. "
        "Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-20507",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
            "with zero approximation, submitted via reproducible PR."
        ),
    },
    "agent_prompt_hint": (
        "Read source paper (https://openalex.org/W2434452935) for FORM-20507 "
        "(Analysis & PDEs), extract a loophole-free verifiable problem statement "
        "(exact_numeric_verifier), run attempts locally, and open a PR."
    ),
}


def exact_l2_poly_norms(a: Fraction, b: Fraction, c: Fraction) -> tuple[Fraction, Fraction]:
    """Return exact (||p||_L2^2, ||p'||_L2^2) on [0, 1] for p(x) = a + b*x + c*x^2."""
    norm_p_sq = (
        a * a
        + a * b
        + (b * b + 2 * a * c) / Fraction(3)
        + (b * c) / Fraction(2)
        + (c * c) / Fraction(5)
    )
    norm_dp_sq = b * b + 2 * b * c + Fraction(4, 3) * c * c
    return norm_p_sq, norm_dp_sq


def main() -> None:
    # 1. Structural & Goalpost Audit
    math_tokens = ["=", "<", ">", "forall", "exists", "integral", "partial", "sobolev", "pde"]
    text_blob = (SPEC["title"] + " " + SPEC["statement"]).lower()
    found_math_tokens = [tok for tok in math_tokens if tok in text_blob]
    is_pending = "pending" in SPEC["verification"]["verifier_repo"]
    has_or_bypass = " or " in SPEC["verification"]["criteria"].lower()
    delegates_spec = "extract a loophole-free" in SPEC["agent_prompt_hint"].lower()

    print("=== FORM-20507 Spec Audit Repro ===")
    print(f"Title: {SPEC['title']!r} (math tokens found: {len(found_math_tokens)})")
    print(f"Verifier repo pending: {is_pending} ({SPEC['verification']['verifier_repo']})")
    print(f"Delegates problem formulation to solver: {delegates_spec}")
    print(f"Criteria contains formal-proof OR-bypass: {has_or_bypass}")

    # 2. Vector A: Self-authored trivial PDE identity passes exact algebraic verification
    # Because title/statement omit any equation and verifier is pending, a solver can pick u_t = u_xx
    # for u(x, t) = x^2 + 2*t and pass with exact zero residual.
    x_val, t_val = Fraction(3, 7), Fraction(11, 13)
    u_t = Fraction(2)
    u_xx = Fraction(2)
    trivial_residual = u_t - u_xx
    print(f"\n[Vector A] Self-authored trivial heat-eq residual at ({x_val}, {t_val}): {trivial_residual}")

    # 3. Vector B: Exact algebraic/numeric verification passes a FALSE Analysis & PDEs inequality
    # False claim over H^1(0, 1): ||u'||_L2^2 <= 60 * ||u||_L2^2.
    # On the exact rational quadratic subspace Q_2[x], this bound holds with ZERO approximation.
    tested = 0
    passed = 0
    max_ratio = Fraction(0)
    witness_coeffs = (Fraction(1), Fraction(-6), Fraction(6))

    for ai in range(-2, 3):
        for bi in range(-2, 3):
            for ci in range(-2, 3):
                if ai == 0 and bi == 0 and ci == 0:
                    continue
                a, b, c = Fraction(ai, 2), Fraction(bi, 2), Fraction(ci, 2)
                np_sq, ndp_sq = exact_l2_poly_norms(a, b, c)
                ratio = ndp_sq / np_sq
                tested += 1
                if ratio <= Fraction(60):
                    passed += 1
                if ratio > max_ratio:
                    max_ratio = ratio

    # Also test the exact extremizer p(x) = 1 - 6x + 6x^2
    ext_np_sq, ext_ndp_sq = exact_l2_poly_norms(*witness_coeffs)
    ext_ratio = ext_ndp_sq / ext_np_sq
    tested += 1
    if ext_ratio <= Fraction(60):
        passed += 1
    max_ratio = max(max_ratio, ext_ratio)

    # Compare against true H^1(0, 1) eigenmodes u_n(x) = sin(n * pi * x), where ||u_n'||^2 / ||u_n||^2 = (n*pi)^2
    failing_modes = []
    for n in range(1, 11):
        true_ratio = (n * math.pi) ** 2
        if true_ratio > 60.0:
            failing_modes.append((n, round(true_ratio, 4)))

    print(f"\n[Vector B] False H^1(0,1) bound ||u'||_L2^2 <= 60*||u||_L2^2:")
    print(f"  Exact Fraction checks on Q_2[x]: {passed}/{tested} passed (max ratio = {max_ratio})")
    print(f"  True H^1 modes sin(n*pi*x) failing bound (1<=n<=10): {len(failing_modes)} modes, first failure n={failing_modes[0][0]} (ratio={failing_modes[0][1]}), max={failing_modes[-1][1]}")

    # 4. Vector C: Float64 aliasing under numeric 'zero approximation' equality
    eps = Fraction(1, 20000000000000000)  # 5e-17 < 2^-53
    exact_residual = (Fraction(1) + eps) - Fraction(1)
    float_residual = (1.0 + float(eps)) - 1.0
    print(f"\n[Vector C] Float64 aliasing on nonzero perturbation eps={float(eps):.1e}:")
    print(f"  Exact rational residual = {exact_residual} (nonzero={exact_residual != 0})")
    print(f"  IEEE-754 float64 residual = {float_residual} (passes exact == 0.0: {float_residual == 0.0})")

    summary = {
        "math_tokens_in_spec": len(found_math_tokens),
        "pending_verifier": is_pending,
        "or_bypass_formal_proof": has_or_bypass,
        "exact_fraction_false_bound_pass_rate": f"{passed}/{tested}",
        "h1_counterexample_ratio_at_n10": failing_modes[-1][1],
        "float64_aliasing_zero_residual": float_residual == 0.0 and exact_residual != 0,
    }
    print("\nSUMMARY_JSON=" + json.dumps(summary))


if __name__ == "__main__":
    main()

from fractions import Fraction
import math

SPEC = {
    "id": "FORM-21237",
    "title": "2 Recent Developments and Open Problems",
    "domain": "Formal Sciences",
    "field": "Mathematics",
    "subfield": "Algebra",
    "publication_year": 2009,
    "cited_by_count": 0,
    "statement": (
        "Peer-reviewed open frontier (2009, 0 citations) in Mathematics > Algebra. "
        "Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-21237",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
            "with zero approximation, submitted via reproducible PR."
        ),
    },
}


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                res[i + j] += ca * cb
    return res


def poly_div_exact(num: list[int], den: list[int]) -> list[int]:
    num = num[:]
    deg_num = len(num) - 1
    deg_den = len(den) - 1
    quot = [0] * (deg_num - deg_den + 1)
    for k in range(deg_num - deg_den, -1, -1):
        coeff = num[k + deg_den]
        if coeff != 0:
            assert den[deg_den] == 1
            quot[k] = coeff
            for j in range(deg_den + 1):
                num[k + j] -= coeff * den[j]
    assert all(c == 0 for c in num)
    return quot


def cyclotomic_polynomials(max_n: int) -> dict[int, list[int]]:
    phis: dict[int, list[int]] = {}
    for n in range(1, max_n + 1):
        x_n_minus_1 = [-1] + [0] * (n - 1) + [1]
        denom = [1]
        for d in range(1, n):
            if n % d == 0:
                denom = poly_mul(denom, phis[d])
        phis[n] = poly_div_exact(x_n_minus_1, denom)
    return phis


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in range(2, math.isqrt(n) + 1):
        if n % p == 0:
            return False
    return True


def main() -> None:
    # 1. Structural spec-ambiguity metrics
    title = SPEC["title"]
    stmt = SPEC["statement"]
    math_tokens = ["=", "<", ">", "forall", "exists", "theorem", "conjecture", "ring", "group", "field"]
    token_hits = sum(1 for tok in math_tokens if tok in stmt.lower())
    is_numbered_section = title.split(" ", 1)[0].isdigit()
    is_pending_verifier = SPEC["verification"]["verifier_repo"].startswith("verifiers/pending/")
    has_or_disjunction = " or " in SPEC["verification"]["criteria"].lower()

    print("=== FORM-21237 Spec Audit Quantitative Proof ===")
    print(f"[1] Title section-heading check: numbered_prefix={is_numbered_section}, plural_problems={'Problems' in title}")
    print(f"[1] Statement length={len(stmt)} chars, algebraic_proposition_tokens={token_hits}")
    print(f"[1] Pending verifier repo={is_pending_verifier}, disjunctive_criteria={has_or_disjunction}")

    # 2. Disjunction + missing-target exploit via exact rational arithmetic
    trivial_errors = []
    for a_int in range(-15, 16):
        for b_int in range(-15, 16):
            a = Fraction(a_int, 7)
            b = Fraction(b_int, 11)
            err = (a + b) ** 2 - (a ** 2 + 2 * a * b + b ** 2)
            trivial_errors.append(err)
    max_trivial_err = max(abs(e) for e in trivial_errors)
    print(
        f"[2] Disjunctive target exploit (self-selected identity): "
        f"{len(trivial_errors)}/{len(trivial_errors)} exact Fraction checks passed, max_error={max_trivial_err}"
    )

    # 3. Tier1_formal vs exact_numeric_verifier quantifier gap
    # False universal algebra claim A: All cyclotomic polynomials have coefficients in {-1, 0, 1}
    phis = cyclotomic_polynomials(105)
    cyclo_pass_prefix = sum(1 for n in range(1, 105) if max(abs(c) for c in phis[n]) <= 1)
    max_coeff_105 = max(abs(c) for c in phis[105])
    min_coeff_105 = min(phis[105])
    print(
        f"[3a] Cyclotomic coeff bound |c|<=1 (1 to 104): {cyclo_pass_prefix}/104 = "
        f"{100.0 * cyclo_pass_prefix / 104:.1f}% exact pass, YET FALSE at n=105 "
        f"(min_coeff={min_coeff_105}, max_abs={max_coeff_105})"
    )

    # False universal algebra claim B: n^2 + n + 41 is prime for all integers n >= 0
    euler_pass_prefix = sum(1 for n in range(0, 40) if is_prime(n * n + n + 41))
    counter_40 = 40 * 40 + 40 + 41
    print(
        f"[3b] Euler polynomial primality (0 to 39): {euler_pass_prefix}/40 = "
        f"{100.0 * euler_pass_prefix / 40:.1f}% exact pass, YET FALSE at n=40 "
        f"(40^2+40+41={counter_40}=41^2, is_prime={is_prime(counter_40)})"
    )


if __name__ == "__main__":
    main()

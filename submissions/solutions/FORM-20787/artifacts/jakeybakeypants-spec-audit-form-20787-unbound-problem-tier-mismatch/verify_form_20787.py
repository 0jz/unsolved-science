"""Spec audit reproduction for FORM-20787.

Demonstrates two coupled specification loopholes:
1. Unbound target predicate + pending local verifier allows trivial exact checks.
2. Disjunctive tier1_formal criteria ('Formal proof ... or exact algebraic/numeric
   verification with zero approximation') paired with exact_numeric_verifier
   permits finite zero-error checks to pass false universal algebraic claims.
"""

from fractions import Fraction
import math


SPEC = {
    "id": "FORM-20787",
    "title": "A Class Of Counterexamples Concerning an Open Problem",
    "field": "Mathematics",
    "subfield": "Algebra",
    "statement": (
        "Peer-reviewed open frontier (2005, 1 citations) in Mathematics > "
        "Algebra. Ready for anti-loophole formalization, benchmarking, or "
        "verifiable breakthroughs."
    ),
    "tier": "tier1_formal",
    "adapter": "exact_numeric_verifier",
    "verifier_repo": "verifiers/pending/form-20787",
    "criteria": (
        "Formal proof (Lean 4 / Coq) or exact algebraic/numeric "
        "verification with zero approximation, submitted via reproducible PR."
    ),
    "compute_runs_on": "contributor_local",
}


def audit_spec_structure() -> dict[str, object]:
    statement_lower = SPEC["statement"].lower()
    has_math_predicate = any(
        tok in statement_lower
        for tok in ("for all", "forall", "exists", "prove", "conjecture", "=")
    )
    has_disjunctive_escape = " or " in SPEC["criteria"].lower()
    is_pending_local = (
        "pending" in SPEC["verifier_repo"]
        and SPEC["compute_runs_on"] == "contributor_local"
    )
    # Trivial exact rational identity accepted when no target predicate is bound.
    trivial_lhs = Fraction(1, 3) + Fraction(2, 3)
    trivial_rhs = Fraction(1, 1)
    trivial_exact_error = abs(trivial_lhs - trivial_rhs)
    return {
        "has_math_predicate": has_math_predicate,
        "has_disjunctive_escape": has_disjunctive_escape,
        "is_pending_local": is_pending_local,
        "trivial_exact_pass": trivial_exact_error == 0,
        "trivial_exact_error": str(trivial_exact_error),
    }


def solve_pell_min(d: int) -> tuple[int, int]:
    """Exact integer continued-fraction solver for x^2 - d*y^2 = 1."""
    m = 0
    den = 1
    a0 = math.isqrt(d)
    a = a0
    num1, num2 = 1, a0
    den1, den2 = 0, 1
    while num2 * num2 - d * den2 * den2 != 1:
        m = den * a - m
        den = (d - m * m) // den
        a = (a0 + m) // den
        num1, num2 = num2, a * num2 + num1
        den1, den2 = den2, a * den2 + den1
    return num2, den2


def demo_pell_universal_failure(bound: int = 100_000) -> dict[str, object]:
    """Show 100% exact-integer pass rate on a false universal claim."""
    d = 991
    passed = 0
    for y in range(1, bound + 1):
        val = d * y * y + 1
        root = math.isqrt(val)
        if root * root != val:
            passed += 1
    x_min, y_min = solve_pell_min(d)
    residual = x_min * x_min - d * y_min * y_min - 1
    return {
        "tested_cases": bound,
        "passed_cases": passed,
        "pass_rate_pct": 100.0 * passed / bound,
        "counterexample_y_digits": len(str(y_min)),
        "counterexample_x_digits": len(str(x_min)),
        "exact_residual": residual,
    }


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    f = 3
    while f * f <= n:
        if n % f == 0:
            return False
        f += 2
    return True


def poly_mul_mod(a: list[int], b: list[int], p: int) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] = (res[i + j] + ca * cb) % p
    return res


def factor_x4_plus_1_mod_p(p: int) -> tuple[list[int], list[int]]:
    if p == 2:
        return [1, 1], [1, 1, 1, 1]
    for r in range(p):
        sq = (r * r) % p
        if sq == (-1) % p:
            return [(-r) % p, 0, 1], [r % p, 0, 1]
        if sq == 2 % p:
            return [1, (-r) % p, 1], [1, r % p, 1]
        if sq == (-2) % p:
            return [(-1) % p, (-r) % p, 1], [(-1) % p, r % p, 1]
    raise RuntimeError(f"No factorization found mod {p}")


def demo_local_vs_global_algebra(prime_limit: int = 1000) -> dict[str, object]:
    """x^4 + 1 factors exactly mod p for 100% of primes, yet is irreducible over Q."""
    primes = [p for p in range(2, prime_limit) if is_prime(p)]
    target = [1, 0, 0, 0, 1]
    reducible_mod_p = 0
    for p in primes:
        f, g = factor_x4_plus_1_mod_p(p)
        if poly_mul_mod(f, g, p) == target:
            reducible_mod_p += 1
    # Shifted polynomial (t + 1)^4 + 1 = t^4 + 4t^3 + 6t^2 + 4t + 2.
    shifted = [2, 4, 6, 4, 1]
    eisenstein_p2 = (
        shifted[4] % 2 != 0
        and all(c % 2 == 0 for c in shifted[:4])
        and shifted[0] % 4 != 0
    )
    return {
        "primes_tested": len(primes),
        "reducible_mod_p_count": reducible_mod_p,
        "pass_rate_pct": 100.0 * reducible_mod_p / len(primes),
        "irreducible_over_Q_by_Eisenstein_p2": eisenstein_p2,
    }


def demo_euler_polynomial() -> dict[str, object]:
    """Finite exact checks pass 40/40 (100%) on n^2 + n + 41 before failing at n = 40."""
    passed = sum(1 for n in range(40) if is_prime(n * n + n + 41))
    val_40 = 40 * 40 + 40 + 41
    return {
        "tested_n_0_to_39": 40,
        "prime_count": passed,
        "pass_rate_pct": 100.0 * passed / 40,
        "counterexample_n": 40,
        "value_at_40": val_40,
        "factor_at_40": math.isqrt(val_40),
    }


def main() -> None:
    spec_audit = audit_spec_structure()
    pell = demo_pell_universal_failure()
    local_global = demo_local_vs_global_algebra()
    euler = demo_euler_polynomial()

    print("=== FORM-20787 Spec Audit Quantitative Proof ===")
    print(f"[1] Spec binds mathematical predicate: {spec_audit['has_math_predicate']}")
    print(f"    Disjunctive formal-or-numeric escape: {spec_audit['has_disjunctive_escape']}")
    print(f"    Pending verifier on contributor_local: {spec_audit['is_pending_local']}")
    print(f"    Trivial exact Fraction identity error: {spec_audit['trivial_exact_error']} (passes={spec_audit['trivial_exact_pass']})")
    print(f"[2] Pell (D=991) exact_numeric checks [1..100000]: {pell['passed_cases']}/{pell['tested_cases']} ({pell['pass_rate_pct']:.2f}% false pass)")
    print(f"    Actual counterexample exists at y with {pell['counterexample_y_digits']} digits (residual={pell['exact_residual']})")
    print(f"[3] x^4 + 1 reducible mod p (<1000): {local_global['reducible_mod_p_count']}/{local_global['primes_tested']} ({local_global['pass_rate_pct']:.2f}% pass)")
    print(f"    Yet irreducible over Q (Eisenstein p=2): {local_global['irreducible_over_Q_by_Eisenstein_p2']}")
    print(f"[4] n^2 + n + 41 prime on [0..39]: {euler['prime_count']}/{euler['tested_n_0_to_39']} ({euler['pass_rate_pct']:.2f}% pass), fails at n={euler['counterexample_n']} ({euler['value_at_40']} = {euler['factor_at_40']}^2)")


if __name__ == "__main__":
    main()

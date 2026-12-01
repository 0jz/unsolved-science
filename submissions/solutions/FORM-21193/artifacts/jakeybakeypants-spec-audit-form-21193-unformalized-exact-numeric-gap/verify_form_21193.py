import math
import time


def audit_spec_metadata():
    spec = {
        "id": "FORM-21193",
        "title": "On an Open Problem of Toth",
        "statement": (
            "Peer-reviewed open frontier (2013, 0 citations) in Mathematics > "
            "Number Theory. Ready for anti-loophole formalization, benchmarking, "
            "or verifiable breakthroughs."
        ),
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-21193",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
            "with zero approximation, submitted via reproducible PR."
        ),
    }
    math_tokens = ["=", "<", ">", "forall", "exists", "sum", "prod", "mod", "gcd"]
    present_math_tokens = [t for t in math_tokens if t in spec["statement"].lower()]
    is_pending = spec["verifier_repo"].startswith("verifiers/pending/")
    allows_numeric_disjunction = " or exact algebraic/numeric verification" in spec["criteria"].lower()
    return {
        "statement_chars": len(spec["statement"]),
        "math_tokens_in_statement": len(present_math_tokens),
        "verifier_pending": is_pending,
        "tier1_numeric_disjunction": (
            spec["tier"] == "tier1_formal"
            and spec["adapter"] == "exact_numeric_verifier"
            and allows_numeric_disjunction
        ),
    }


def exact_pell_counterexample(d, bound):
    """Check false claim 'for all n >= 1, d*n^2 + 1 is not a square' on [1, bound],
    then find the exact minimal counterexample via integer continued fractions."""
    passed = 0
    for n in range(1, bound + 1):
        val = d * n * n + 1
        root = math.isqrt(val)
        if root * root != val:
            passed += 1

    a0 = math.isqrt(d)
    m, den, a = 0, 1, a0
    p_prev, p_curr = 1, a0
    q_prev, q_curr = 0, 1
    steps = 0
    while p_curr * p_curr - d * q_curr * q_curr != 1:
        m = den * a - m
        den = (d - m * m) // den
        a = (a0 + m) // den
        p_prev, p_curr = p_curr, a * p_curr + p_prev
        q_prev, q_curr = q_curr, a * q_curr + q_prev
        steps += 1

    lhs = d * q_curr * q_curr + 1
    rhs = p_curr * p_curr
    return {
        "bound": bound,
        "exact_checks_passed": passed,
        "false_pass_rate": passed / bound,
        "counterexample_n": q_curr,
        "counterexample_digits": len(str(q_curr)),
        "exact_equality_holds": (lhs == rhs),
        "cf_steps": steps,
    }


def verify_ungrounded_menon_identity(max_n):
    """Verify Menon's identity exactly with zero approximation on [1, max_n] to
    show an unformalized spec cannot distinguish relevant from arbitrary claims."""
    exact_matches = 0
    for n in range(1, max_n + 1):
        lhs = sum(math.gcd(k - 1, n) for k in range(1, n + 1) if math.gcd(k, n) == 1)
        phi_n = sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)
        tau_n = sum(1 for d in range(1, n + 1) if n % d == 0)
        if lhs == phi_n * tau_n:
            exact_matches += 1
    return exact_matches, max_n


def main():
    t0 = time.perf_counter()
    meta = audit_spec_metadata()
    pell = exact_pell_counterexample(991, 100000)
    menon_ok, menon_total = verify_ungrounded_menon_identity(150)
    elapsed = time.perf_counter() - t0

    print("=== FORM-21193 Spec Audit Quantitative Proof ===")
    print(f"Statement length (chars): {meta['statement_chars']}")
    print(f"Math operators/quantifiers in statement: {meta['math_tokens_in_statement']}")
    print(f"Verifier repo still pending: {meta['verifier_pending']}")
    print(f"Tier-1 formal permits exact_numeric_verifier disjunction: {meta['tier1_numeric_disjunction']}")
    print("--- Bounded Exact-Numeric Soundness Failure (D=991) ---")
    print(
        f"Bounded exact checks passed: {pell['exact_checks_passed']}/{pell['bound']} "
        f"({pell['false_pass_rate'] * 100:.2f}%, zero approximation)"
    )
    print(
        f"Minimal exact counterexample n: {pell['counterexample_n']} "
        f"({pell['counterexample_digits']} digits, CF steps={pell['cf_steps']})"
    )
    print(f"Counterexample satisfies 991*n^2 + 1 == m^2 exactly: {pell['exact_equality_holds']}")
    print("--- Unbound Predicate Substitution (Menon's Identity) ---")
    print(f"Arbitrary exact arithmetic identity passed: {menon_ok}/{menon_total} (100.00%, zero approximation)")
    print(f"Runtime: {elapsed:.4f}s")


if __name__ == "__main__":
    main()

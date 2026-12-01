import math
from fractions import Fraction
import time


SPEC = {
    "id": "FORM-21142",
    "title": "From a problem to an open problem",
    "subfield": "Number Theory",
    "statement": (
        "Peer-reviewed open frontier (2016, 0 citations) in Mathematics > "
        "Number Theory. Ready for anti-loophole formalization, benchmarking, "
        "or verifiable breakthroughs."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-21142",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric "
            "verification with zero approximation, submitted via reproducible PR."
        ),
        "compute_runs_on": "contributor_local",
    },
}


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    limit = math.isqrt(n)
    for d in range(3, limit + 1, 2):
        if n % d == 0:
            return False
    return True


def smallest_prime_factor(n: int) -> int:
    if n % 2 == 0:
        return 2
    limit = math.isqrt(n)
    for d in range(3, limit + 1, 2):
        if n % d == 0:
            return d
    return n


def audit_spec_completeness() -> None:
    stmt = SPEC["statement"]
    math_tokens = ["=", "<", ">", "+", "^", "forall", "exists"]
    token_hits = sum(stmt.count(tok) for tok in math_tokens)
    print("[1] Spec Completeness & Target Anchoring Audit")
    print(f"  problem_id       : {SPEC['id']}")
    print(f"  title            : {SPEC['title']!r}")
    print(f"  statement_chars  : {len(stmt)}")
    print(f"  math_token_hits  : {token_hits} (boilerplate only; no theorem or equation)")
    print(f"  verifier_repo    : {SPEC['verification']['verifier_repo']} (unimplemented)")
    print(f"  compute_runs_on  : {SPEC['verification']['compute_runs_on']}")

    lhs = Fraction(1, 1) + Fraction(1, 1)
    rhs = Fraction(2, 1)
    abs_err = abs(lhs - rhs)
    print(f"  vacuous_exact_ok : 1 + 1 == 2 -> {lhs == rhs}, abs_error={abs_err}")


def demonstrate_tier_adapter_mismatch() -> None:
    print("\n[2] Tier vs Adapter Mismatch (tier1_formal vs exact_numeric_verifier)")

    # Case A: Euler's prime-generating polynomial n^2 + n + 41
    euler_bound = 40
    euler_passes = sum(1 for n in range(euler_bound) if is_prime(n * n + n + 41))
    euler_fail_val = 40 * 40 + 40 + 41
    euler_fail_factor = smallest_prime_factor(euler_fail_val)
    print(
        f"  Case A (n^2 + n + 41 prime): {euler_passes}/{euler_bound} "
        f"({100.0 * euler_passes / euler_bound:.2f}%) exact pass for 0 <= n <= 39; "
        f"FAILS at n=40 ({euler_fail_val} = {euler_fail_factor} * {euler_fail_val // euler_fail_factor})"
    )

    # Case B: Fermat's conjecture that 2^(2^n) + 1 is always prime
    fermat_bound = 5
    fermat_passes = sum(1 for n in range(fermat_bound) if is_prime((1 << (1 << n)) + 1))
    f5 = (1 << (1 << 5)) + 1
    f5_factor = smallest_prime_factor(f5)
    print(
        f"  Case B (F_n = 2^(2^n)+1 prime): {fermat_passes}/{fermat_bound} "
        f"({100.0 * fermat_passes / fermat_bound:.2f}%) exact pass for 0 <= n <= 4; "
        f"FAILS at n=5 ({f5} = {f5_factor} * {f5 // f5_factor})"
    )

    # Case C: Euler's quartic sum-of-powers conjecture (a^4 + b^4 + c^4 = d^4)
    max_d = 60
    fourth = [x**4 for x in range(max_d + 1)]
    fourth_map = {fourth[x]: x for x in range(1, max_d + 1)}
    limit = fourth[max_d]
    checked = 0
    bounded_hits = 0
    for a in range(1, max_d + 1):
        fa = fourth[a]
        for b in range(a, max_d + 1):
            fab = fa + fourth[b]
            if fab + fourth[b] > limit:
                break
            for c in range(b, max_d + 1):
                s = fab + fourth[c]
                if s > limit:
                    break
                checked += 1
                if s in fourth_map:
                    bounded_hits += 1

    lhs_elkies = 95800**4 + 217519**4 + 414560**4
    rhs_elkies = 422481**4
    print(
        f"  Case C (no a^4+b^4+c^4=d^4): {checked}/{checked} (100.00%) "
        f"exact confirmation for d <= {max_d} (counterexamples={bounded_hits}); "
        f"FAILS at Elkies counterexample (abs_error={abs(lhs_elkies - rhs_elkies)})"
    )
    assert euler_passes == 40 and euler_fail_val == 41 * 41
    assert fermat_passes == 5 and f5 == 641 * 6700417
    assert bounded_hits == 0 and lhs_elkies == rhs_elkies


if __name__ == "__main__":
    t0 = time.perf_counter()
    audit_spec_completeness()
    demonstrate_tier_adapter_mismatch()
    elapsed = time.perf_counter() - t0
    print(f"\nRepro completed in {elapsed:.4f}s: confirmed 3 independent spec loopholes.")

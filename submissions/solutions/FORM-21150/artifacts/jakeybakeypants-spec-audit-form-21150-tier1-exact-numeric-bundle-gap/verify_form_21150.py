import fractions
import math
import time


def is_prime_exact(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    limit = math.isqrt(n)
    d = 3
    while d <= limit:
        if n % d == 0:
            return False
        d += 2
    return True


def main() -> None:
    t0 = time.perf_counter()

    spec = {
        "id": "FORM-21150",
        "title": "Three open problems and a conjecture",
        "subfield": "Number Theory",
        "statement": (
            "Peer-reviewed open frontier (2015, 0 citations) in Mathematics > "
            "Number Theory. Ready for anti-loophole formalization, benchmarking, "
            "or verifiable breakthroughs."
        ),
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-21150",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric "
            "verification with zero approximation, submitted via reproducible PR."
        ),
    }

    bundled_claims_in_title = 4
    has_formal_predicate = any(
        tok in spec["statement"] for tok in ("=", "<", ">", "forall", "exists")
    )
    verifier_implemented = not spec["verifier_repo"].startswith("verifiers/pending/")
    tier_adapter_mismatch = (
        spec["tier"] == "tier1_formal" and spec["adapter"] == "exact_numeric_verifier"
    )
    criteria_allows_numeric_or = (
        " or exact algebraic/numeric verification" in spec["criteria"]
    )

    print("=== FORM-21150 SPEC AUDIT REPRO ===")
    print(f"Title bundled claim count       : {bundled_claims_in_title} (3 open problems + 1 conjecture)")
    print(f"Statement has formal predicate  : {has_formal_predicate}")
    print(f"Verifier repo implemented       : {verifier_implemented} ({spec['verifier_repo']})")
    print(f"Tier vs adapter mismatch        : {tier_adapter_mismatch} ({spec['tier']} vs {spec['adapter']})")
    print(f"Criteria permits OR-bypass      : {criteria_allows_numeric_or}")
    print(f"Single-claim coverage ratio     : {1 / bundled_claims_in_title:.2%} (1 of {bundled_claims_in_title} claims)")

    poly_passes = sum(1 for n in range(40) if is_prime_exact(n * n + n + 41))
    poly_counterexample = 40 * 40 + 40 + 41
    assert poly_passes == 40
    assert not is_prime_exact(poly_counterexample)

    fermat_passes = sum(1 for n in range(5) if is_prime_exact((1 << (1 << n)) + 1))
    f5 = (1 << (1 << 5)) + 1
    assert fermat_passes == 5
    assert f5 % 641 == 0 and not is_prime_exact(f5)

    bound = 100
    p4 = [i ** 4 for i in range(bound + 1)]
    max_d = math.isqrt(math.isqrt(3 * (bound ** 4))) + 2
    p4_set = {i ** 4 for i in range(1, max_d + 1)}
    checked_tuples = 0
    found_below_bound = 0
    for a in range(1, bound + 1):
        pa = p4[a]
        for b in range(a, bound + 1):
            pab = pa + p4[b]
            for c in range(b, bound + 1):
                checked_tuples += 1
                if (pab + p4[c]) in p4_set:
                    found_below_bound += 1
    assert found_below_bound == 0

    a_ce, b_ce, c_ce, d_ce = 95800, 217519, 414560, 422481
    diff_exact = fractions.Fraction(a_ce ** 4 + b_ce ** 4 + c_ce ** 4 - d_ce ** 4, 1)
    assert diff_exact == 0

    elapsed = time.perf_counter() - t0
    print("\n--- Exact Numeric Verification Soundness Gap (approx_error = 0) ---")
    print(f"Case A (n^2+n+41 prime, 0<=n<=39) : {poly_passes}/40 ({poly_passes / 40:.1%}) exact pass | refuted at n=40 ({poly_counterexample}=41*41)")
    print(f"Case B (Fermat F_n prime, 0<=n<=4): {fermat_passes}/5 ({fermat_passes / 5:.1%}) exact pass | refuted at n=5 ({f5}=641*{f5 // 641})")
    print(f"Case C (Euler k=4, a<=b<=c<=100)  : {checked_tuples}/{checked_tuples} (100.0%) exact pass | refuted at (95800,217519,414560,422481), diff={diff_exact}")
    print(f"Elapsed: {elapsed:.4f}s")


if __name__ == "__main__":
    main()

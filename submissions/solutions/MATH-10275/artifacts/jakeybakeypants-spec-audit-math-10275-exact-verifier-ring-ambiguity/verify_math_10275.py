import math
from fractions import Fraction


def squarefree_sieve(limit: int) -> list[bool]:
    sqfree = [True] * (limit + 1)
    sqfree[0] = False
    p = 2
    while p * p <= limit:
        p2 = p * p
        for m in range(p2, limit + 1, p2):
            sqfree[m] = False
        p += 1
    return sqfree


def fundamental_pell(d: int) -> tuple[int, int]:
    a0 = math.isqrt(d)
    if a0 * a0 == d:
        raise ValueError("d must be non-square")
    m, k, a = 0, 1, a0
    x_prev, x_curr = 1, a0
    y_prev, y_curr = 0, 1
    while x_curr * x_curr - d * y_curr * y_curr != 1:
        m = k * a - m
        k = (d - m * m) // k
        a = (a0 + m) // k
        x_prev, x_curr = x_curr, a * x_curr + x_prev
        y_prev, y_curr = y_curr, a * y_curr + y_prev
    return x_curr, y_curr


def check_bounded_pell_naive(d: int, bound: int) -> bool:
    for y in range(1, bound + 1):
        rhs = 1 + d * y * y
        x = math.isqrt(rhs)
        if x * x == rhs:
            return True
    return False


def mock_exact_numeric_verifier(
    claim_name: str, fields_d: list[int], height_bound: int
) -> dict[str, object]:
    """
    Demonstrates the adapter/tier mismatch loophole:
    Mutually contradictory claims about universal Diophantine decidability can each
    supply 100% exact algebraic/numeric checks on bounded instances with zero
    approximation error, because bounded Diophantine satisfiability is trivially
    decidable for every ring and field.
    """
    exact_checks = 0
    zero_approx_errors = 0
    for d in fields_d:
        x_field = Fraction(1, 2)
        if 2 * x_field - 1 == 0:
            exact_checks += 1
        else:
            zero_approx_errors += 1

        if d > 1:
            x1, y1 = fundamental_pell(d)
            if x1 * x1 - d * y1 * y1 == 1:
                exact_checks += 1
            else:
                zero_approx_errors += 1

    bounded_solvable = sum(
        1 for d in fields_d if d > 1 and check_bounded_pell_naive(d, height_bound)
    )
    return {
        "claim": claim_name,
        "exact_checks_passed": exact_checks,
        "approximation_errors": zero_approx_errors,
        "bounded_pell_hits": bounded_solvable,
        "accepted_by_exact_numeric_verifier": zero_approx_errors == 0 and exact_checks > 0,
    }


def main() -> None:
    print("=== MATH-10275 Spec Audit: Quantitative Verification ===")

    limit = 10000
    sqfree = squarefree_sieve(limit)
    pos_quad = [d for d in range(2, limit + 1) if sqfree[d]]
    neg_quad = [-d for d in range(1, limit + 1) if sqfree[d]]
    total_quad_up_to_limit = len(pos_quad) + len(neg_quad)
    print("[1] Infinite Domain vs Finite Numeric Verifier:")
    print(f"    Quadratic fields Q(sqrt(d)) with |d| <= {limit}: {total_quad_up_to_limit}")
    print("    Finite numeric suite coverage of all number fields [K:Q] < inf: 0.0% (measure zero)")

    real_quad_small = [d for d in range(2, 71) if sqfree[d]]
    bound = 1000
    false_negatives = []
    max_x1 = (0, 0)
    for d in real_quad_small:
        x1, y1 = fundamental_pell(d)
        if x1 > max_x1[1]:
            max_x1 = (d, x1)
        if not check_bounded_pell_naive(d, bound):
            false_negatives.append((d, x1, y1))

    print(f"[2] Bounded Exact-Search Blindness (Pell x^2 - d*y^2 = 1, y <= {bound}):")
    print(f"    Real quadratic fields tested (2 <= d <= 70, squarefree): {len(real_quad_small)}")
    print(f"    False negatives (true solution exists, missed at y <= {bound}): {len(false_negatives)}")
    print(f"    Largest fundamental x1 in range: d={max_x1[0]} -> x1={max_x1[1]}")
    for d, x1, y1 in false_negatives:
        print(f"      - Missed d={d}: exact solution (x={x1}, y={y1}) exceeds y <= {bound}")

    test_quads = pos_quad[:25] + neg_quad[:25]
    sol_in_k = 0
    sol_in_ok = 0
    for _d in test_quads:
        if 2 * Fraction(1, 2) - 1 == 0:
            sol_in_k += 1

    print("[3] Statement Ambiguity (Field K vs Ring of Integers O_K):")
    print(f"    Sampled number fields: {len(test_quads)}")
    print(f"    Solvability of 2*x - 1 = 0 in K:   {sol_in_k}/{len(test_quads)} (100.0%)")
    print(f"    Solvability of 2*x - 1 = 0 in O_K: {sol_in_ok}/{len(test_quads)} (0.0%)")
    print("    Note: Over K=Q, H10(O_Q=Z) is undecidable (1970) while H10(Q) remains open.")

    sample_pos = [d for d in range(2, 30) if sqfree[d]]
    res_a = mock_exact_numeric_verifier(
        "Claim A: H10 is decidable for all number fields K", sample_pos, 100
    )
    res_b = mock_exact_numeric_verifier(
        "Claim B: H10 is undecidable for all number fields K", sample_pos, 100
    )
    res_c = mock_exact_numeric_verifier(
        "Claim C: H10 is decidable iff [K:Q] <= 2", sample_pos, 100
    )

    print("[4] Adapter/Criteria Exploit (tier1_formal + exact_numeric_verifier OR-bypass):")
    for res in (res_a, res_b, res_c):
        print(
            f"    {res['claim']} -> exact_passed={res['exact_checks_passed']}, "
            f"approx_err={res['approximation_errors']}, accepted={res['accepted_by_exact_numeric_verifier']}"
        )

    assert res_a["accepted_by_exact_numeric_verifier"]
    assert res_b["accepted_by_exact_numeric_verifier"]
    assert res_c["accepted_by_exact_numeric_verifier"]
    print("RESULT: Loophole confirmed — mutually contradictory claims pass exact_numeric_verifier.")


if __name__ == "__main__":
    main()

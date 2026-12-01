from fractions import Fraction
import math


def audit_spec_metadata() -> dict:
    spec = {
        "id": "FORM-20672",
        "title": "On the open problem OQ. 482",
        "subfield": "Geometry & Topology",
        "statement": (
            "Peer-reviewed open frontier (2001, 2 citations) in Mathematics "
            "\u203a Geometry & Topology. Ready for anti-loophole "
            "formalization, benchmarking, or verifiable breakthroughs."
        ),
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-20672",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric "
            "verification with zero approximation, submitted via reproducible PR."
        ),
    }
    math_tokens = ["=", "<", ">", "forall", "exists", "theorem", "conjecture", "inequality"]
    statement_lower = spec["statement"].lower()
    has_math_spec = any(tok in statement_lower for tok in math_tokens)
    has_or_bypass = " or " in spec["criteria"].lower()
    is_pending_verifier = "pending/" in spec["verifier_repo"]
    return {
        "has_math_spec": has_math_spec,
        "has_or_bypass": has_or_bypass,
        "is_pending_verifier": is_pending_verifier,
        "tier": spec["tier"],
        "adapter": spec["adapter"],
    }


def demonstrate_exact_rational_grid_bypass() -> dict:
    cx = Fraction(1, 100)
    cy = Fraction(1, 100)
    r_sq = Fraction(1, 250) ** 2

    def f_exact(x: Fraction, y: Fraction) -> Fraction:
        return (x - cx) ** 2 + (y - cy) ** 2 - r_sq

    grid_den = 50
    total_points = 0
    passed_points = 0
    min_grid_val = None

    for i in range(grid_den + 1):
        x = Fraction(i, grid_den)
        for j in range(grid_den + 1):
            y = Fraction(j, grid_den)
            val = f_exact(x, y)
            total_points += 1
            if val >= 0:
                passed_points += 1
            if min_grid_val is None or val < min_grid_val:
                min_grid_val = val

    counterexample_val = f_exact(cx, cy)
    return {
        "total_points": total_points,
        "passed_points": passed_points,
        "pass_rate_pct": 100.0 * passed_points / total_points,
        "min_grid_val": min_grid_val,
        "counterexample_point": (cx, cy),
        "counterexample_val": counterexample_val,
    }


def demonstrate_discrete_universal_bypass() -> dict:
    def moser_regions(n: int) -> int:
        return math.comb(n, 4) + math.comb(n, 2) + 1

    checked = 5
    exact_matches = sum(1 for n in range(1, checked + 1) if moser_regions(n) == 2 ** (n - 1))
    n_fail = 6
    actual_n6 = moser_regions(n_fail)
    claimed_n6 = 2 ** (n_fail - 1)
    return {
        "checked_prefix": checked,
        "exact_matches": exact_matches,
        "prefix_pass_rate_pct": 100.0 * exact_matches / checked,
        "n_fail": n_fail,
        "actual_n6": actual_n6,
        "claimed_n6": claimed_n6,
    }


def main() -> None:
    meta = audit_spec_metadata()
    grid = demonstrate_exact_rational_grid_bypass()
    disc = demonstrate_discrete_universal_bypass()

    print("=== FORM-20672 Spec Audit Quantitative Proof ===")
    print(f"1. Metadata audit: tier={meta['tier']}, adapter={meta['adapter']}")
    print(
        f"   has_math_spec={meta['has_math_spec']}, "
        f"is_pending_verifier={meta['is_pending_verifier']}, "
        f"has_or_bypass={meta['has_or_bypass']}"
    )
    print("2. Exact zero-approximation rational grid verification of false universal inequality:")
    print(f"   Grid checks passed: {grid['passed_points']}/{grid['total_points']} ({grid['pass_rate_pct']:.2f}%)")
    print(f"   Minimum exact value on grid: {grid['min_grid_val']} (> 0)")
    print(f"   Exact counterexample at {grid['counterexample_point']}: {grid['counterexample_val']} (< 0)")
    print("3. Exact integer verification on bounded prefix of false universal identity:")
    print(f"   Prefix n=1 to {disc['checked_prefix']} passed: {disc['exact_matches']}/{disc['checked_prefix']} ({disc['prefix_pass_rate_pct']:.2f}%)")
    print(f"   Counterexample at n={disc['n_fail']}: actual={disc['actual_n6']} != claimed={disc['claimed_n6']}")

    assert not meta["has_math_spec"]
    assert meta["is_pending_verifier"]
    assert meta["has_or_bypass"]
    assert grid["passed_points"] == grid["total_points"] == 2601
    assert grid["min_grid_val"] == Fraction(23, 125000)
    assert grid["counterexample_val"] == Fraction(-1, 62500)
    assert disc["exact_matches"] == 5
    assert disc["actual_n6"] == 31 and disc["claimed_n6"] == 32
    print("ALL ASSERTIONS PASSED: Tier-1 formal vs exact_numeric_verifier loophole verified.")


if __name__ == "__main__":
    main()

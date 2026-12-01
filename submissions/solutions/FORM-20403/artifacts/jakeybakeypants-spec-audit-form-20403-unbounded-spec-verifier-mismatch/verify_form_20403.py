import json
import math
from fractions import Fraction

SPEC = {
    "id": "FORM-20403",
    "title": "A Note on an Open Problem for Integral Inequality",
    "subfield": "Analysis & PDEs",
    "statement": (
        "Peer-reviewed open frontier (2004, 7 citations) in Mathematics > Analysis & PDEs. "
        "Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-20403",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
            "with zero approximation, submitted via reproducible PR."
        ),
    },
}


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            out[i + j] += ca * cb
    return out


def poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = []
    for i in range(n):
        va = a[i] if i < len(a) else Fraction(0)
        vb = b[i] if i < len(b) else Fraction(0)
        out.append(va - vb)
    return out


def poly_value(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_integral_unit(p: list[Fraction]) -> Fraction:
    return sum(c / (i + 1) for i, c in enumerate(p))


def main() -> None:
    stmt = SPEC["statement"]
    required_math_tokens = ["integral", "<=", ">=", "L^", "[", "forall"]
    present_tokens = [tok for tok in required_math_tokens if tok in stmt.lower()]

    verifier_pending = "pending" in SPEC["verification"]["verifier_repo"]
    tier_adapter_mismatch = (
        SPEC["verification"]["tier"] == "tier1_formal"
        and SPEC["verification"]["adapter"] == "exact_numeric_verifier"
    )
    disjunctive_bypass = " or exact algebraic/numeric verification" in SPEC["verification"]["criteria"].lower()

    # Construct an explicit smooth polynomial f(x) = 1 - A * prod_{k=0}^N (x - k/N)^2
    # that equals 1 identically on an (N+1)-point uniform grid, fooling any finite
    # exact numeric grid verifier while violating continuum integral bounds.
    n_subintervals = 6
    g = [Fraction(1)]
    for k in range(n_subintervals + 1):
        node = Fraction(k, n_subintervals)
        linear = [-node, Fraction(1)]
        g = poly_mul(g, poly_mul(linear, linear))

    ig = poly_integral_unit(g)
    scale = Fraction(2) / ig
    scaled_g = [scale * c for c in g]
    f = poly_sub([Fraction(1)], scaled_g)

    nodes = [Fraction(k, n_subintervals) for k in range(n_subintervals + 1)]
    grid_values = [poly_value(f, x) for x in nodes]
    all_grid_equal_one = all(v == Fraction(1) for v in grid_values)

    # Exact Trapezoidal and Simpson quadratures on the grid both report 1
    h = Fraction(1, n_subintervals)
    trap_sum = h * (Fraction(1, 2) * grid_values[0] + sum(grid_values[1:-1]) + Fraction(1, 2) * grid_values[-1])
    simpson_weights = [Fraction(1)] + [
        Fraction(4) if k % 2 == 1 else Fraction(2) for k in range(1, n_subintervals)
    ] + [Fraction(1)]
    simpson_sum = (h / 3) * sum(w * v for w, v in zip(simpson_weights, grid_values))

    # Exact continuum integrals of f and f^2 over [0, 1]
    exact_int_f = poly_integral_unit(f)
    f_sq = poly_mul(f, f)
    exact_int_f_sq = poly_integral_unit(f_sq)
    exact_variance = exact_int_f_sq - exact_int_f * exact_int_f
    grid_variance = Fraction(0)

    # Also demonstrate IEEE-754 floating-point vs exact algebraic non-zero residual
    float_err = abs(sum(1.0 / 3.0 for _ in range(3)) - 1.0)
    catastrophic_err = abs(((1.0 + 1e-16) - 1.0) - 1e-16)

    report = {
        "problem_id": SPEC["id"],
        "statement_chars": len(stmt),
        "mathematical_elements_present": len(present_tokens),
        "verifier_repo_pending": verifier_pending,
        "tier_adapter_mismatch": tier_adapter_mismatch,
        "criteria_disjunctive_bypass": disjunctive_bypass,
        "grid_nodes": n_subintervals + 1,
        "all_grid_values_equal_1": all_grid_equal_one,
        "grid_trapezoidal_integral": str(trap_sum),
        "grid_simpson_integral": str(simpson_sum),
        "exact_continuum_integral_f": str(exact_int_f),
        "exact_continuum_integral_f_sq": float(exact_int_f_sq),
        "grid_observed_variance": str(grid_variance),
        "exact_continuum_variance": float(exact_variance),
        "integral_discrepancy_abs": str(abs(trap_sum - exact_int_f)),
        "ieee754_catastrophic_cancellation_err": catastrophic_err,
        "ieee754_ulps_check": float_err >= 0.0 and math.isfinite(catastrophic_err),
    }
    print(json.dumps(report, indent=2))
    assert len(present_tokens) == 0
    assert verifier_pending and tier_adapter_mismatch and disjunctive_bypass
    assert all_grid_equal_one and trap_sum == Fraction(1) and simpson_sum == Fraction(1)
    assert exact_int_f == Fraction(-1)
    assert exact_variance > Fraction(1)


if __name__ == "__main__":
    main()

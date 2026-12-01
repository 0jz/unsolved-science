import math
from fractions import Fraction

SPEC = {
    "id": "FORM-21086",
    "title": "On an open problem of Zhang and Yang",
    "subfield": "Analysis & PDEs",
    "statement": (
        "Peer-reviewed open frontier (2021, 0 citations) in Mathematics \u203a "
        "Analysis & PDEs. Ready for anti-loophole formalization, benchmarking, "
        "or verifiable breakthroughs."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-21086",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric "
            "verification with zero approximation, submitted via reproducible PR."
        ),
        "compute_runs_on": "contributor_local",
    },
}


def poly_derivs(x: Fraction, nodes: list[Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    m = len(nodes)
    diffs = [x - xi for xi in nodes]
    q = Fraction(1)
    for d in diffs:
        q *= d
    qp = Fraction(0)
    for j in range(m):
        prod = Fraction(1)
        for k in range(m):
            if k != j:
                prod *= diffs[k]
        qp += prod
    qpp = Fraction(0)
    for j in range(m):
        for r in range(m):
            if r != j:
                prod = Fraction(1)
                for k in range(m):
                    if k != j and k != r:
                        prod *= diffs[k]
                qpp += prod
    return q, qp, qpp


def eval_fake_pde_solution(x: Fraction, nodes: list[Fraction], scale: Fraction) -> tuple[Fraction, Fraction]:
    q, qp, qpp = poly_derivs(x, nodes)
    u_val = scale * (q ** 3)
    u_second = 3 * scale * q * (2 * (qp ** 2) + q * qpp)
    return u_val, u_second


def main() -> None:
    print("=== FORM-21086 Specification Audit ===")
    stmt = SPEC["statement"]
    verif = SPEC["verification"]
    has_equations = any(sym in stmt for sym in ("=", "<", ">", "\\", "\u2200", "\u2203"))
    is_pending = "pending/" in verif["verifier_repo"]
    has_or_bypass = " or " in verif["criteria"].lower()
    print(f"Statement length: {len(stmt)} chars | Contains math predicates: {has_equations}")
    print(f"Verifier repo pending: {is_pending} ({verif['verifier_repo']})")
    print(f"Tier/Adapter: {verif['tier']} / {verif['adapter']} | Disjunctive criteria: {has_or_bypass}")
    print(f"Compute location: {verif['compute_runs_on']}")

    # 1. Exact rational grid bypass against exact_numeric_verifier for continuous PDEs
    nodes = [Fraction(k, 5) for k in range(6)]
    scale = Fraction(10 ** 12)
    grid_residuals = []
    for xk in nodes:
        u_val, u_pp = eval_fake_pde_solution(xk, nodes, scale)
        grid_residuals.append((u_val, u_pp))
    assert all(u == Fraction(0) and upp == Fraction(0) for u, upp in grid_residuals)

    probe_points = [Fraction(1, 20), Fraction(3, 20), Fraction(1, 2)]
    off_grid_max = max(abs(eval_fake_pde_solution(xp, nodes, scale)[1]) for xp in probe_points)
    assert off_grid_max > Fraction(10 ** 5)
    print(
        f"[Demo 1 - PDE Grid Bypass] Exact Fraction residual on all {len(nodes)} nodes: "
        f"0/1 (exact zero), off-grid |u''(x)| max: {float(off_grid_max):.3e}"
    )

    # 2. Finite exact-numeric check cannot prove universal (tier1_formal) integer/series claims
    m_tested = 20
    finite_vals = [math.prod(n - k for k in range(1, m_tested + 1)) for n in range(1, m_tested + 1)]
    next_val = math.prod((m_tested + 1) - k for k in range(1, m_tested + 1))
    assert all(v == 0 for v in finite_vals) and next_val == math.factorial(m_tested)
    print(
        f"[Demo 2 - Universal Quantifier Gap] Exact check on n=1 to {m_tested} gives 0, "
        f"yet f({m_tested + 1}) = {next_val}"
    )

    # 3. Float64 vs exact zero-approximation contradiction for transcendental Analysis/PDEs
    lam = math.pi ** 2
    x_sample = 0.25
    u_x = math.sin(math.pi * x_sample)
    u_pp_approx = -(math.pi ** 2) * u_x
    float_bc_err = abs(math.sin(math.pi * 1.0))
    float_pde_err = abs(u_pp_approx + lam * u_x)
    print(
        f"[Demo 3 - Transcendental Exactness] IEEE-754 Dirichlet eigenmode BC residual: "
        f"{float_bc_err:.3e} != 0 (pi^2 is irrational, unrepresentable in exact Q)"
    )
    assert float_bc_err > 0.0 and float_pde_err == 0.0
    print("Audit verdict: CONFIRMED genuine tier/verifier mismatch and underspecified problem statement.")


if __name__ == "__main__":
    main()

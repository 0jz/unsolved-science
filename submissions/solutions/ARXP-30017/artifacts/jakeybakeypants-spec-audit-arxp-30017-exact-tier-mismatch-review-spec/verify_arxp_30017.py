"""
Spec Audit Repro for ARXP-30017: Open Problems in Heavy Quarkonium Physics
Demonstrates:
1. Unformulated review-paper statement and pending verifier.
2. Tier1_formal zero-approximation impossibility under QCD running-coupling scale variation.
3. Exact zero-residual parameter unidentifiability in unconstrained NRQCD observables.
"""

import math


def alpha_s_1loop(mu: float, nf: int = 4, lambda_qcd: float = 0.215) -> float:
    b0 = (33.0 - 2.0 * nf) / (12.0 * math.pi)
    return 1.0 / (b0 * math.log((mu * mu) / (lambda_qcd * lambda_qcd)))


def jpsi_hadronic_width_lo(alpha_s: float, m_c: float, r0_sq_over_m2: float) -> float:
    coeff = (10.0 * (math.pi * math.pi - 9.0)) / (9.0 * math.pi)
    return coeff * (alpha_s ** 3) * r0_sq_over_m2 * m_c


def main() -> None:
    spec = {
        "id": "ARXP-30017",
        "statement": (
            "Some recent progress and a personal selection of open problems in heavy "
            "quarkonium physics (spectroscopy, decay and production) inspired by the "
            "activity of the Quarkonium Working Group are reviewed."
        ),
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/arxp-30017",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
            "with zero approximation, submitted via reproducible PR."
        ),
    }

    print("=== ARXP-30017 Spec Audit Quantitative Verification ===")
    print(f"Statement length: {len(spec['statement'])} chars (multi-topic review abstract)")
    print(f"Verification tier/adapter: {spec['tier']} / {spec['adapter']}")
    print(f"Verifier status: {spec['verifier_repo']} (unimplemented)")

    m_c = 1.5
    r0_sq_over_m2 = 0.36
    scales = [0.5 * m_c, m_c, 2.0 * m_c, 4.0 * m_c]
    widths = []
    for mu in scales:
        a_s = alpha_s_1loop(mu)
        w = jpsi_hadronic_width_lo(a_s, m_c, r0_sq_over_m2)
        widths.append((mu, a_s, w))

    w_min = min(x[2] for x in widths)
    w_max = max(x[2] for x in widths)
    rel_spread = (w_max - w_min) / widths[1][2] * 100.0
    print("\n[1] Perturbative Scale Dependence vs. Zero-Approximation Criteria:")
    for mu, a_s, w in widths:
        print(f"  mu = {mu:4.2f} GeV -> alpha_s = {a_s:.5f}, Gamma_LO = {w:.6e} GeV")
    print(f"  Relative scale uncertainty across [0.5*m_c, 4*m_c]: {rel_spread:.2f}%")

    c1 = 0.042
    c8 = 1.350
    target_sigma = 0.500

    regimes = [
        ("Color-singlet only", target_sigma / c1, 0.0),
        ("Balanced mixture", 0.5 * target_sigma / c1, 0.5 * target_sigma / c8),
        ("Color-octet only", 0.0, target_sigma / c8),
        ("Unphysical negative O1", -10.0, (target_sigma - c1 * (-10.0)) / c8),
    ]

    print("\n[2] Exact Zero-Residual Parameter Unidentifiability (sigma = c1*<O1> + c8*<O8>):")
    for label, o1, o8 in regimes:
        pred = c1 * o1 + c8 * o8
        err = abs(pred - target_sigma)
        print(f"  {label:24s}: <O1>={o1:8.4f}, <O8>={o8:8.4f} -> err={err:.2e}")

    assert rel_spread > 50.0
    assert all(abs((c1 * o1 + c8 * o8) - target_sigma) < 1e-12 for _, o1, o8 in regimes)
    print("\nAUDIT RESULT: CONFIRMED SPEC LOOPHOLE (tier mismatch + unconstrained multi-problem review).")


if __name__ == "__main__":
    main()

import json
import math

SPEC = {
    "id": "ARXP-30013",
    "title": "Relativistic Jets: Open Problems and Challenges",
    "subfield": "Particle & High-Energy Physics",
    "statement": (
        "Outstanding questions in the study of relativistic jets in their "
        "various astrophysical settings are discussed in the context of a "
        "general dynamical model."
    ),
    "tier": "tier1_formal",
    "adapter": "exact_numeric_verifier",
    "verifier_repo": "verifiers/pending/arxp-30013",
    "criteria": (
        "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
        "with zero approximation, submitted via reproducible PR."
    ),
}


def audit_spec_completeness(spec):
    words = spec["statement"].split()
    has_numbers = any(ch.isdigit() for ch in spec["statement"])
    has_equations = any(sym in spec["statement"] for sym in ("=", "<", ">", "+", "^"))
    verifier_pending = "pending/" in spec["verifier_repo"]
    return {
        "statement_word_count": len(words),
        "statement_char_count": len(spec["statement"]),
        "has_quantitative_numbers": has_numbers,
        "has_mathematical_relations": has_equations,
        "verifier_pending": verifier_pending,
    }


def solve_jet_kinematics_for_beta_app(beta_app, theta_rad):
    """Exact algebraic inversion of beta_app = beta*sin(theta)/(1 - beta*cos(theta))."""
    denom = math.sin(theta_rad) + beta_app * math.cos(theta_rad)
    beta = beta_app / denom
    if not (0.0 < beta < 1.0):
        raise ValueError("No physical subluminal solution for given theta_rad")
    gamma = 1.0 / math.sqrt(1.0 - beta * beta)
    doppler = 1.0 / (gamma * (1.0 - beta * math.cos(theta_rad)))
    beta_app_check = (beta * math.sin(theta_rad)) / (1.0 - beta * math.cos(theta_rad))
    residual = abs(beta_app_check - beta_app)
    return {
        "theta_deg": math.degrees(theta_rad),
        "beta": beta,
        "gamma": gamma,
        "doppler_delta": doppler,
        "beaming_boost_alpha_0_7": doppler ** 3.7,
        "kinetic_power_proxy": gamma * (gamma - 1.0) * beta,
        "exact_residual": residual,
    }


def trivial_tautology_exploit(beta):
    """Trivial Lorentz identity with zero numeric residual solving no open question."""
    gamma = 1.0 / math.sqrt(1.0 - beta * beta)
    residual = abs(gamma * gamma * (1.0 - beta * beta) - 1.0)
    return {"beta": beta, "gamma": gamma, "lorentz_identity_residual": residual}


def main():
    completeness = audit_spec_completeness(SPEC)

    target_beta_app = 5.0
    thetas = [0.02, 0.20, 0.385]
    solutions = [solve_jet_kinematics_for_beta_app(target_beta_app, t) for t in thetas]

    deltas = [s["doppler_delta"] for s in solutions]
    beams = [s["beaming_boost_alpha_0_7"] for s in solutions]
    kinetics = [s["kinetic_power_proxy"] for s in solutions]
    max_residual = max(s["exact_residual"] for s in solutions)

    tautology = trivial_tautology_exploit(0.99)

    report = {
        "problem_id": SPEC["id"],
        "spec_audit_metrics": completeness,
        "degeneracy_demo_target_beta_app": target_beta_app,
        "exact_solutions": solutions,
        "degeneracy_ratios": {
            "max_exact_residual": max_residual,
            "doppler_factor_ratio_max_min": max(deltas) / min(deltas),
            "beaming_luminosity_ratio_max_min": max(beams) / min(beams),
            "kinetic_power_proxy_ratio_max_min": max(kinetics) / min(kinetics),
        },
        "trivial_tautology_exploit": tautology,
    }

    print(json.dumps(report, indent=2))
    assert completeness["verifier_pending"] is True
    assert completeness["has_quantitative_numbers"] is False
    assert completeness["has_mathematical_relations"] is False
    assert max_residual < 1e-13
    assert report["degeneracy_ratios"]["beaming_luminosity_ratio_max_min"] > 1e5
    assert tautology["lorentz_identity_residual"] < 1e-15


if __name__ == "__main__":
    main()

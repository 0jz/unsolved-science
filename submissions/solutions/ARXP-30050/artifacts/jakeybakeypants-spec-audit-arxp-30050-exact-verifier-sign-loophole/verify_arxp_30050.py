import cmath
import math
import random
from fractions import Fraction


def audit_metadata():
    spec = {
        "id": "ARXP-30050",
        "title": "Finite-density lattice QCD and sign problem: current status and open problems",
        "subfield": "Optics & Photonics",
        "scinet_subfield_id": "physics-astronomy__optics-photonics",
        "statement": (
            "This an English translation of a review of finite-density lattice QCD. "
            "The original version in Japanese appeared in Soryushiron Kenkyu Vol 31 (2020) No. 1."
        ),
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/arxp-30050",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
            "with zero approximation, submitted via reproducible PR."
        ),
    }
    print("=== ARXP-30050 Specification Audit ===")
    print(f"Title: {spec['title']}")
    print(f"Listed subfield: {spec['subfield']} ({spec['scinet_subfield_id']}) -> MISCLASSIFIED (lattice QCD is hep-lat / Nuclear & Particle Physics)")
    print(f"Statement length: {len(spec['statement'])} chars -> BIBLIOGRAPHIC NOTE ONLY (no concrete problem, gauge group, action, or observable)")
    print(f"Verification: tier={spec['tier']}, adapter={spec['adapter']}, repo={spec['verifier_repo']} (missing/pending)\n")


def det_u1_fermion(theta: float, mass_param: float, mu: complex) -> complex:
    return 2.0 * math.cosh(mass_param) + cmath.exp(mu + 1j * theta) + cmath.exp(-mu - 1j * theta)


def phase_quenched_z1(mass_param: float, mu: complex, n_grid: int = 1024) -> float:
    total = 0.0
    for k in range(n_grid):
        theta = 2.0 * math.pi * k / n_grid
        total += abs(det_u1_fermion(theta, mass_param, mu))
    return total / n_grid


def sample_pq_angle(rng: random.Random, mass_param: float, mu: float) -> tuple[float, complex]:
    envelope = 2.0 * math.cosh(mass_param) + 2.0 * math.cosh(mu)
    while True:
        theta = 2.0 * math.pi * rng.random()
        d = det_u1_fermion(theta, mass_param, mu)
        if rng.random() * envelope <= abs(d):
            return theta, d / abs(d)


def demonstrate_sign_loophole():
    m = math.log(2.0)
    mu_zero = 0.0
    mu_imag = 0.7j
    mu_real = math.log(4.0)

    z1_exact_frac = Fraction(5, 2)
    z1_exact = float(z1_exact_frac)

    z1_pq_mu0 = phase_quenched_z1(m, mu_zero)
    z1_pq_imag = phase_quenched_z1(m, mu_imag)

    print("=== Loophole 1: Unspecified Chemical Potential Regime (Sign-Free Bypass) ===")
    print(f"mu = 0.0:  exact Z_1 = {z1_exact_frac} ({z1_exact:.6f}), Z_1_pq = {z1_pq_mu0:.6f}, <e^(i*phi)>_1 = {z1_exact / z1_pq_mu0:.12f}")
    print(f"mu = 0.7i: exact Z_1 = {z1_exact_frac} ({z1_exact:.6f}), Z_1_pq = {z1_pq_imag:.6f}, <e^(i*phi)>_1 = {z1_exact / z1_pq_imag:.12f}")
    print("-> Without specifying real mu_B > 0, an exact solver passes trivially in sign-free regimes.\n")

    z1_pq_real = phase_quenched_z1(m, mu_real)
    avg_phase_1 = z1_exact / z1_pq_real
    delta_f = -math.log(avg_phase_1)
    pq_rel_err = abs(math.log(z1_pq_real) - math.log(z1_exact)) / math.log(z1_exact)

    print("=== Loophole 2: Exponential Sign Decay vs Exact-Numeric Criterion (mu = ln(4) > m = ln(2)) ===")
    print(f"Single-site exact Z_1 = {z1_exact_frac} ({z1_exact:.6f}), Z_1_pq = {z1_pq_real:.6f}")
    print(f"Single-site <e^(i*phi)>_1 = {avg_phase_1:.6f}, free-energy difference Delta_f = {delta_f:.6f}")
    for vol in (4, 16, 64, 256):
        avg_phase_v = avg_phase_1 ** vol
        req_samples = 1.0 / (avg_phase_v ** 2)
        print(
            f"  V = {vol:3d}: <e^(i*phi)>_V = {avg_phase_v:.3e}, "
            f"MC samples needed ~ {req_samples:.2e}, "
            f"phase-quenched ln(Z)/V error = {pq_rel_err * 100:.1f}%"
        )

    rng = random.Random(42)
    vol_mc = 16
    n_samples = 4000
    phase_sum = 0.0
    phase_sq_sum = 0.0
    for _ in range(n_samples):
        prod_phase = 1.0 + 0.0j
        for _ in range(vol_mc):
            _, unit_phase = sample_pq_angle(rng, m, mu_real)
            prod_phase *= unit_phase
        re_p = prod_phase.real
        phase_sum += re_p
        phase_sq_sum += re_p * re_p

    mc_mean = phase_sum / n_samples
    mc_var = (phase_sq_sum / n_samples) - mc_mean * mc_mean
    mc_se = math.sqrt(max(mc_var, 0.0) / n_samples)
    true_phase_16 = avg_phase_1 ** vol_mc
    snr = abs(true_phase_16) / mc_se

    print(f"\n=== Empirical Phase-Quenched Reweighting Test (V={vol_mc}, N={n_samples} exact PQ samples) ===")
    print(f"True <e^(i*phi)>_16       = {true_phase_16:.6e}")
    print(f"MC reweighting estimate   = {mc_mean:.6e} +/- {mc_se:.6e}")
    print(f"Signal-to-noise ratio     = {snr:.4f} (< 0.02 -> signal drowned in noise; cannot meet zero-approx criterion)")


if __name__ == "__main__":
    audit_metadata()
    demonstrate_sign_loophole()

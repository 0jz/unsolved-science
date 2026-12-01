import math
import random
import statistics

C_KM_S = 299792.458


def luminosity_distance_mpc(z: float, h0: float, omega_m: float, steps: int = 2000) -> float:
    """Flat Lambda-CDM luminosity distance via composite Simpson integration."""
    if z <= 0.0:
        return 0.0
    if steps % 2 != 0:
        steps += 1
    omega_l = 1.0 - omega_m
    dz = z / steps

    def integrand(zp: float) -> float:
        return 1.0 / math.sqrt(omega_m * ((1.0 + zp) ** 3) + omega_l)

    total = integrand(0.0) + integrand(z)
    for i in range(1, steps):
        weight = 4.0 if i % 2 == 1 else 2.0
        total += weight * integrand(i * dz)
    comoving_integral = total * (dz / 3.0)
    return (1.0 + z) * (C_KM_S / h0) * comoving_integral


def gw_polarizations(d_l_mpc: float, iota_rad: float) -> tuple[float, float]:
    """Leading-order GW inspiral polarization amplitudes (arbitrary units)."""
    cos_i = math.cos(iota_rad)
    h_plus = (1.0 + cos_i * cos_i) / (2.0 * d_l_mpc)
    h_cross = cos_i / d_l_mpc
    return h_plus, h_cross


def main() -> None:
    print("=== ASTR-10087 Spec Audit Repro (stdlib-only) ===")

    # 1. Missing observables/dataset -> exact_numeric_verifier cannot identify parameters
    z_test = 0.1
    cosmologies = {
        "Planck_LCDM": (67.4, 0.315),
        "SH0ES_LCDM": (73.04, 0.300),
        "Unphysical_Toy": (1000.0, 0.990),
    }
    print("\n[1] Parameter unidentifiability under zero-approximation algebraic check:")
    for name, (h0, om) in cosmologies.items():
        dl_a = luminosity_distance_mpc(z_test, h0, om, steps=2000)
        dl_b = luminosity_distance_mpc(z_test, h0, om, steps=4000)
        residual = abs(dl_a - dl_b)
        print(f"  {name:16s} (H0={h0:6.2f}, Om={om:.3f}): dL={dl_a:9.4f} Mpc, exact_res={residual:.3e} Mpc")
        assert residual < 1e-12

    # 2. Inclination-distance degeneracy and empirical noise break zero-approximation verification
    dl_face_on = 40.7
    hp_ref, hx_ref = gw_polarizations(dl_face_on, 0.0)
    iota_tilted = math.radians(35.0)
    cos_t = math.cos(iota_tilted)
    dl_degenerate = dl_face_on * (1.0 + cos_t * cos_t) / 2.0
    hp_deg, hx_deg = gw_polarizations(dl_degenerate, iota_tilted)
    print("\n[2] GW standard-siren inclination-distance degeneracy (h_plus identical):")
    print(f"  Face-on (iota=0 deg, dL={dl_face_on:.2f} Mpc): h_plus={hp_ref:.6e}, h_cross={hx_ref:.6e}")
    print(f"  Tilted  (iota=35 deg, dL={dl_degenerate:.2f} Mpc): h_plus={hp_deg:.6e}, h_cross={hx_deg:.6e}")
    print(f"  |h_plus_face - h_plus_tilted| = {abs(hp_ref - hp_deg):.3e} (exact degeneracy in h_plus)")
    assert abs(hp_ref - hp_deg) < 1e-15

    # 3. Realistic GW170817-like mock catalog vs exact_numeric_verifier tolerance
    rng = random.Random(42)
    h0_true, om_true = 70.0, 0.30
    z_true = 0.0099
    dl_true = luminosity_distance_mpc(z_true, h0_true, om_true)
    n_events = 500
    abs_residuals = []
    rel_residuals = []
    for _ in range(n_events):
        # ~6% distance uncertainty + 200 km/s peculiar velocity scatter
        dl_obs = dl_true * rng.gauss(1.0, 0.06)
        z_obs = z_true + rng.gauss(0.0, 200.0 / C_KM_S)
        dl_pred = luminosity_distance_mpc(max(z_obs, 1e-5), h0_true, om_true)
        err = abs(dl_obs - dl_pred)
        abs_residuals.append(err)
        rel_residuals.append(err / dl_true)

    mean_abs = statistics.mean(abs_residuals)
    mean_rel = statistics.mean(rel_residuals)
    min_abs = min(abs_residuals)
    print("\n[3] True cosmology evaluated against 500 realistic GW standard-siren mocks:")
    print(f"  True dL(z={z_true}) = {dl_true:.3f} Mpc")
    print(f"  Mean |dL_obs - dL_true| = {mean_abs:.3f} Mpc ({mean_rel * 100.0:.2f}% relative error)")
    print(f"  Min  |dL_obs - dL_true| = {min_abs:.4f} Mpc (still >> 1e-12 exact tolerance)")
    assert min_abs > 1e-4

    print("\nCONCLUSION: tier1_formal + exact_numeric_verifier ('zero approximation')")
    print("  simultaneously admits arbitrary unphysical cosmologies and rejects real")
    print("  standard-siren observations; problem statement lacks defined observables.")


if __name__ == "__main__":
    main()

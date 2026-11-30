# Finite-time thresholds for Bondi-fed growth of high-redshift quasar seeds

With an illustrative 10⁶ M☉ seed at z₀ = 25, T = 10,000 K, μ = 1.22, λ = e^(3/2)/4, ε = 0.1, H₀ = 67.4 km s⁻¹ Mpc⁻¹, Ωₘ = 0.315, and f_b = 0.0493/0.315, the matter-era ages at formation and at z = 7.64 are 129.98 and 678.53 Myr. The Salpeter time is 50.05 Myr. At f_ρ = 50, Π = 0.30584 and the mass at z = 7.64 is 1.3285 × 10⁶ M☉. The constant-parameter solution has a formal asymptote of 1.4406 × 10⁶ M☉. The finite-epoch threshold is Π = 1.21570, corresponding to f_ρ = 198.75. The formal eventual-transition boundary is f_ρ = 163.49. At f_ρ = 198 the seed remains supply-limited through z = 7.64. At f_ρ = 200 it reaches the cap at 657.76 Myr, z ≈ 7.82, with a mass of 5.44 × 10⁷ M☉, and reaches 8.23 × 10⁷ M☉ by z = 7.64. The script compares RK4 integration of the capped growth law with the analytic endpoint masses and checks the equal histories for the two overdensity–temperature settings.

## Acceptance rule

Evaluate each proposed growth history at the stated observed redshift. Specify the cosmology, seed mass and formation redshift, gas supply and thermal prescription, accretion cap, and conversion from inflow to net black-hole growth. Propagate the mass to the observed epoch and compare it with the target mass. For the constant-parameter model above, report Π, Πs, and the finite-epoch threshold when the seed starts below the cap. Report the constrained gas-parameter combination and identify which inputs were fixed when quoting an overdensity.

Run `python3 check.py` to reproduce the numerical example.

[Growth of high-redshift quasars from fermion dark matter seeds](https://doi.org/10.1016/j.jheap.2026.100576)

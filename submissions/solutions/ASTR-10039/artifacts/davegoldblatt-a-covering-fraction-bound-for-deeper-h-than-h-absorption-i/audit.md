# A covering-fraction bound for deeper Hβ than Hα absorption in Little Red Dots

Using adopted effective oscillator strengths fα = 0.6407 and fβ = 0.1193 and approximate wavelengths of 6562.8 and 4861.3 Å gives k = fβλβ/(fαλ α) = 0.1379269, where λ α denotes the Hα wavelength. A fully covered screen with τα = 0.693147 and a 60%-covered screen with τα = 1.791759 both yield Dα = 0.50. Their predicted Hβ depths are 0.0912 and 0.1314. For illustrative depths Dα = 0.30 and Dβ = 0.40, requiring Cβ ≤ 1 gives τα ≥ 3.7036. At that minimum, Cβ = 1, Cα = 0.3076 and Cβ/Cα = 3.2512. At higher finite optical depth the contrast remains strictly above 4/3. In the Doppler line-centre approximation with b = 100 km/s, the minimum n = 2 neutral-hydrogen column is 5.88 × 10¹³ cm⁻². The depths and Doppler parameter are illustrative inputs.

## Acceptance rule

For tests of a uniform foreground screen, compare the two Balmer lines at matched velocities against modeled unabsorbed continuum and emission profiles. Account for blending and instrumental broadening before applying the depth test. Assume a common n = 2 column over each covered portion, the same Doppler profile for both transitions, and negligible emission or scattering into the troughs. Use effective flux covering fractions for the two lines. With Dᵢ = Cᵢ(1 − exp(−τᵢ)), τβ = kτα and k < 1, an inverted depth ratio requires Cβ/Cα > Dβ/Dα at every finite optical depth. The ratio decreases toward Dβ/Dα as both lines saturate, because (1 − exp(−t))/(1 − exp(−kt)) decreases with t for 0 < k < 1. Require a proposed screen to satisfy both covering fractions and the independent Balmer-break constraint in a joint spectral model.

Run `python3 check.py` to reproduce the numerical example.

[Multiphase Gas Structure in JWST Little Red Dots](https://doi.org/10.21203/rs.3.rs-11486004/v1)

# What peak and 2 kpc circular speeds constrain in a Burkert dwarf halo

For spherical Burkert halos with G = 4.30091 × 10⁻³ pc (km/s)² M☉⁻¹, compare illustrative settings (Σ, r₀) of (100 M☉ pc⁻², 2 kpc) and (200 M☉ pc⁻², 1 kpc). On the 0.001 grid, g(x)/x peaks at x = 3.245 with value 0.86062. Both halos have Vmax ≈ 48.23 km/s, at radii of approximately 6.49 and 3.24 kpc. Their circular speeds at 2 kpc are 37.0747 and 46.3849 km/s, a ratio of 1.2511. At fixed Vmax and fixed measurement radius, d ln V/d ln Σ = ½[xg′(x)/g(x) − 1], which equals 0.4830 at x = 1. A local log-linear extrapolation of a 10% speed increase gives a 21.8% increase in Σ. Solving the finite change on the rising branch gives approximately 24.7%. At fixed peak speed, V(2 kpc) increases with Σ while 2 kpc is inside the peak and decreases with Σ once it is outside, so the branch matters for inversion.

## Acceptance rule

For dwarf-disc tests using peak and inner rotation speeds, declare the halo family and compare models at the same peak speed, with the inner speed evaluated at the same physical radius. Use the resolved curve to locate the inner measurement relative to the peak before inferring Σ. For observational comparisons, propagate uncertainties in inclination, pressure support, non-circular motions and the stellar and gas contributions through the same rotation-curve model for all cases. Support any attribution to assembly history with an independent history indicator or a controlled comparison of formation models.

Run `python3 check.py` to reproduce the numerical example.

[The universal rotation curve of dwarf disc galaxies](https://doi.org/10.1093/mnras/stw3055)

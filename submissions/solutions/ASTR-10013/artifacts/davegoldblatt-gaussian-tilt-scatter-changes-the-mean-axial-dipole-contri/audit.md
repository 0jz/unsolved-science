# Gaussian tilt scatter changes the mean axial dipole contribution of bipolar magnetic regions

For Gaussian tilts, E[sin²(α)] = [1 − cos(2μ) exp(−2σ²)]/2. The code compares both moments with midpoint quadrature. At μ = 6°, the attenuation factor for σ = 30° is 0.87190236, corresponding to a 12.81% mean-source loss. Increasing σ from 15° to 30° at fixed μ multiplies the mean by 0.90230. A deterministic 6° tilt and a Gaussian tilt with μ = 6.8855° and σ = 30° both give a normalized mean of 0.10453. The latter gives a per-region standard deviation of 0.4565. For a cycle average over 1,000 independent, equally weighted regions with fixed count, its relative standard deviation from tilt scatter is 0.1381. The deterministic tilt gives zero variance from this source.

## Acceptance rule

For a Babcock–Leighton model test of tilt scatter, define the axial dipole source statistic and report its mean and dispersion. Run a matched control that preserves the expected source at each modeled emergence latitude, using the same flux and polarity-separation weights and the same emergence and transport prescriptions. For the fixed-weight Gaussian model, match sin(μ) exp(−σ²/2), within the allowed tilt range. Then compare source dispersion and the resulting magnetic-cycle statistics. For an observational comparison, estimate the conditional regional source dispersion with measurement uncertainty and account for unequal region weights, variable counts, and correlations before interpreting cycle-to-cycle spread.

Run `python3 check.py` to reproduce the numerical example.

[Solar Cycle Variability Induced by Tilt Angle Scatter in a Babcock–Leighton Solar Dynamo Model](https://doi.org/10.3847/1538-4357/aa8636)

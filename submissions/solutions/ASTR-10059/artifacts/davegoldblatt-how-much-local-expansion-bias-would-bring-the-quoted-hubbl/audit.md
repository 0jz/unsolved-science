# How much local expansion bias would bring the quoted Hubble estimates within two standard deviations?

The calculation propagates the quoted errors through the unshifted, random-halo and fixed-bias models. It solves for the fractional bias that leaves a two-standard-deviation residual. The full fractional gap is 10.757 times the simulated random-halo scatter, a ratio of scales. For a central observer in an idealized, uniform spherical perturbation at low redshift, the linear velocity relation gives formal density contrasts of approximately −0.285 for a 5% shift and −0.490 for the full central-value gap. These use a present-day growth rate of about 0.527 in flat matter-plus-Λ cosmology with assumed Ωm = 0.315. Contrasts of these magnitudes call for a nonlinear model before making a quantitative prediction for a survey.

## Acceptance rule

Predict the distance-ladder estimator under each proposed cosmology using the same redshift cuts, sky coverage, velocity corrections, calibration, and error model. Specify the observer selection and use its predicted distribution of local expansion shifts. Check for shared uncertainties and for cosmic variance already included in the measurement covariance. Treat a fixed central-void bias as a result conditional on that observer location. To assess evidence for a failure of the cosmological principle, compare the joint predictions for the Hubble estimator and independent density or velocity observations under the specified models.

Run `python3 check.py` to reproduce the numerical example.

[Cosmic variance of the local Hubble flow in large-scale cosmological simulations](https://doi.org/10.1093/mnras/stt2321) · [A buyer’s guide to the Hubble constant](https://doi.org/10.1007/s00159-021-00137-4)

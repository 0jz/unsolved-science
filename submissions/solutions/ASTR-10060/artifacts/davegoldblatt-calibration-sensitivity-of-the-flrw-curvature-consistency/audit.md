# Calibration sensitivity of the FLRW curvature-consistency test

Simpson integration and centered differences recover Ω_k = 0.1 to within 10⁻⁶ at z = 0.5, 1 and 2 in the open fiducial model with Ω_m = 0.3. In the flat fiducial model, d at those redshifts is 0.440984, 0.771427 and 1.209471. Multiplying H by 1.01 while holding H0, D_M and D_M′ fixed gives exact curvature shifts of 0.103359, 0.033776 and 0.013741 from 0.0201/d². The largest symmetric fractional H bias that keeps the absolute shift within 0.01 in each bin is 0.09719%, 0.29711% and 0.72875%, respectively. For a bias shared across the bins, keeping the absolute z = 0.5 minus z = 2 curvature contrast within 0.01 requires a symmetric bias bound of 0.11208% under the same fixed-input assumptions.

## Acceptance rule

For bins with nonzero transverse comoving distance, fit a single curvature parameter to the reconstructed estimator across redshift. Propagate the joint covariance of H, H0, D_M and D_M′ through the fit and constrain shared calibration biases with calibration data. Use distance duality when inferring D_M from luminosity distances. Report the sensitivity to fractional biases in H and D_M′, which is 2[E d′]²/d² for either input when the others are fixed. Assess any departure from constant curvature against the resulting contrast uncertainties. Constant curvature is a necessary FLRW consistency condition.

Run `python3 check.py` to reproduce the numerical example.

[A General Test of the Copernican Principle](https://doi.org/10.1103/physrevlett.101.011301) · [Curvature versus distances: Testing the FLRW cosmology](https://doi.org/10.1103/physrevd.90.023012)

# Two sectoral modes separate deep rotation from outer-shell rotation in a fixed-depth Saturn toy model

Configuration A rotates uniformly with a period of 10 h 33 min 34 s. Configuration B has a deep period of 10 h 34 min 34 s and an outer shell above 0.9 planetary radii. The normalized radial kernel for a sectoral Kelvin mode is (2m + 1)s^(2m), with s = r/R. The shell weights are 0.40951 for m = 2 and 0.5217031 for m = 3. Solving with the unrounded shell excess makes the m = 2 pattern speeds identical in the model and leaves a +0.235508 deg/day difference in m = 3. The shell excess corresponds to 34.5 m/s at the equator at the shell base for the adopted radius of 60,268 km. The determinant of the two-mode sensitivity matrix is 0.0373977. In the joint fit, the deep-rate response to residual pattern-speed errors is 9.30009 times the m = 2 error minus 5.47507 times the m = 3 error. A hypothetical +0.05 deg/day error in the m = 2 residual alone therefore raises the inferred deep angular velocity by 0.46500 deg/day and lowers the inferred deep period by 21.60 s to first order. Holding the shell excess fixed gives a 4.65 s decrease. These results assume slow rotation to first order, homogeneous density, fixed shell depth, and known mode baselines. They quantify the inversion in this model using synthetic pattern speeds.

## Acceptance rule

For a ring-seismology estimate, define the deep rotation parameter, the wind-profile parameters, and the structural assumptions used to compute the mode baselines. Evaluate the sensitivity of the fitted modes to those parameters and state which constraints come from the observations and which come from priors. Propagate observational errors and plausible errors in the modeled mode shifts through the joint fit. Report the resulting uncertainty in the deep period.

Run `python3 check.py` to reproduce the numerical example.

[Impacts of zonal winds on planetary oscillations and Saturn ring seismology](https://doi.org/10.1093/mnras/stac1957)

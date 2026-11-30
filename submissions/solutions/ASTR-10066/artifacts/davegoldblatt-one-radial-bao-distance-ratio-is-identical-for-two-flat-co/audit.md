# One radial BAO distance ratio is identical for two flat cosmologies with different dark energy histories

At z_1 = 0.51 and z_2 = 1.32, the common squared radial distance ratio is 2.565750, with f_1 = 1.1243781, f_2 = 0.9304035 and matched Ω_m = 0.348522. The two squared ratios D_H(0.51)²/D_H(2.33)² are 6.79665 for ΛCDM and 6.88653 for CPL. The unsquared ratio differs by 0.659%. For this fixed pair, a three-standard-deviation separation in the second ratio alone corresponds to a standard uncertainty of 0.00219 in the log ratio.

## Acceptance rule

For flat backgrounds containing pressureless matter and dark energy, neglect radiation and use E²(z) = Ω_m A(z) + (1 − Ω_m)f(z), where A(z) = (1 + z)³ and f(z) = (1 + z)^{3(1 + w_0 + w_a)} exp[−3w_a z/(1 + z)]. Form D_H(z_1)/D_H(z_2) from both radial BAO distances using the same sound horizon, so the sound horizon and H_0 cancel. For a specified CPL history and reference squared ratio R, solve Ω_m = (R f_1 − f_2)/[(A_2 − f_2) − R(A_1 − f_1)]. Report a unique interior match when the denominator is nonzero and 0 < Ω_m < 1. Evaluate a second ratio for the resulting fixed pair. For a three-standard-deviation separation of their predictions using that second ratio alone, require its log-ratio standard uncertainty to be at most one third of the absolute predicted log-ratio difference. When propagating distance errors, include the covariance between the two log distances.

Run `python3 check.py` to reproduce the numerical example.

[DESI DR2 results. II. Measurements of baryon acoustic oscillations and cosmological constraints](https://doi.org/10.1103/tr6y-kpc6)

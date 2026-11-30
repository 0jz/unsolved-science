# Eccentricity sensitivity of central-transit durations within a 3% band

Integrating the transit-weighted angular density over the band from 0.97 to 1.03 gives fractions of 1.0000, 0.9472, 0.1925, and 0.0588 for e = 0, 0.03, 0.1, and 0.3, respectively. Midpoint quadrature over 200,000 angles provides an independent numerical check, with a discretization bound below 0.00003 in these examples. All orientations fall inside the band through e = 0.0295502, rounded. At e = 0.3, the duration is exactly circular at two orientations, approximately 188.83° and 351.17°. These fractions describe noiseless durations under the stated geometry.

## Acceptance rule

For a catalog contribution using eccentricity to distinguish formation mechanisms, identify the competing mechanisms and their population predictions for eccentricity and multiplicity. Forward-model each prediction through the same survey geometry, detection model, and duration likelihood, including impact parameter and stellar-parameter uncertainty. Check whether simulated populations from each mechanism can be recovered in both observed transit-multiplicity groups. Report the central-transit overlap fraction as an analytic benchmark and state the duration band separately from the measurement likelihood.

Run `python3 check.py` to reproduce the numerical example.

[The California-Kepler Survey. VIII. Eccentricities of Kepler Planets and Tentative Evidence of a High-metallicity P](https://doi.org/10.3847/1538-3881/ab1009)

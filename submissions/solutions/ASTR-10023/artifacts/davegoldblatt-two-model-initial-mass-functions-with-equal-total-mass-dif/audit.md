# Two model initial mass functions with equal total mass differ by about 48% in their brown-dwarf-to-star ratios

Set dN/dlog10(m) to 1 at m = 1 solar mass. Use a lognormal below that mass and a continuous m^(-1.35) tail above it. Integrate over 0.01 to 100 solar masses and adopt 0.075 solar masses as the model hydrogen-burning boundary. With log10-mass standard deviations of 0.70 and 0.60, the characteristic masses are 0.08000 and approximately 0.12204 solar masses. Analytic integration gives total masses of 1.83683 solar masses per unit normalization for both models. The stellar counts are 3.061 and 3.071, and the brown-dwarf counts are 2.309 and 1.568. The first model has about 1.473 times as many brown dwarfs per unit normalization and about 1.477 times as many brown dwarfs per star as the second.

## Acceptance rule

For each test of IMF invariance across initial conditions, specify the environments, the individual-object or unresolved-system convention, the mass intervals, the normalization, and the tolerance for agreement. To test the substellar shape in this example, compare the number of objects from 0.01 to 0.075 solar masses with the number from 0.075 to 100 solar masses. Apply a common mass calibration or propagate calibration differences, account for age and stellar evolution when inferring birth masses, and model completeness and unresolved multiplicity over both intervals. Report the ratio and its uncertainty for each environment and compare them at the stated tolerance.

Run `python3 check.py` to reproduce the numerical example.

[A Universal Stellar Initial Mass Function? A Critical Look at Variations](https://doi.org/10.1146/annurev-astro-082708-101642) · [Galactic Stellar and Substellar Initial Mass Function](https://doi.org/10.1086/376392)

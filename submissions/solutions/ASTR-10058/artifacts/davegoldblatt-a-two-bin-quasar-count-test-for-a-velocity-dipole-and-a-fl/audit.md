# A two-bin quasar count test for a velocity dipole and a flux-independent tracer dipole

Equal-sized bins arise in an example with cumulative slopes of 1.75 and 2.0 at the faint limit and the split. Let the slope rise linearly with log flux between those limits, over a width of ln(2)/1.875, and continue at 2.0 above the split. The low bin then has effective slope 1.5 and the open high bin has slope 2.0. Matching the two models in the low bin leaves a difference of 0.00149226 in their predicted bin contrasts. For two equally populated independent bins on a uniformly sampled full sky, the leading Poisson variance of the difference along a fixed axis is 12/N. At N = 1.36 million, the standard deviation is 0.00297044 and the expected separation is 0.50237 standard deviations. An expected separation of three standard deviations requires approximately 48.50 million sources under these assumptions. The calculation does not estimate the covariance of the actual CatWISE selection.

## Acceptance rule

Fit projected count dipoles in disjoint flux bins with a common, independently specified axis. For a bin with flux edges L and U, let C(S) be counts above flux S and x(S) = −d ln C/d ln S. Use the effective slope [x(L)C(L) − x(U)C(U)]/[C(L) − C(U)]. For a bin open at the bright end, use the slope at its lower edge when the bright-end boundary term vanishes. Under a common spectral index α with flux density proportional to frequency to the power −α, a common intrinsic projected amplitude D_int and first-order motion, fit D_j = β[2 + (1 + α)x_eff,j] + D_int. Use the joint covariance and check for changes in populations, spectra, completeness, and intrinsic clustering across bins. The resulting velocity constrains the CMB interpretation conditional on the shared rest-frame model.

Run `python3 check.py` to reproduce the numerical example.

[A Test of the Cosmological Principle with Quasars](https://doi.org/10.3847/2041-8213/abdd40) · [Tomographic redshift dipole: testing the cosmological principle](https://doi.org/10.1088/1475-7516/2024/09/077)

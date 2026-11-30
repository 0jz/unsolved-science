# Bulge composition shifts the pooled M–σ slope from 4.249 to 5.975 in a matched synthetic sample

Construct a noiseless sample from the published central fits using pseudobulges at 70, 90 and 110 km s⁻¹ and early-type bulges at 150, 200, 250 and 300 km s⁻¹. Construct the control by placing both model predictions at each dispersion with weights of 3/7 and 4/7, respectively. This preserves the total weight at each dispersion and in each class. Fit both samples by weighted least squares in log space. Check the pooled slopes, the class offsets and the control slope against the class-fraction-weighted mean of the published slopes. The dispersions are illustrative inputs, and the residuals describe these noiseless constructions.

## Acceptance rule

For each proposed origin, specify the bulge classes and velocity-dispersion range it predicts. Compare predicted and observed slopes and normalizations within those classes using the same dispersion definition and selection function, and propagate measurement errors and intrinsic scatter. For a model that covers both classes, test their normalization difference at a prespecified dispersion within their shared observed range. Flag any offset based on extrapolation when the classes lack shared coverage. Apply the same comparison to competing origins and require a prediction that distinguishes them before assigning a physical cause.

Run `python3 check.py` to reproduce the numerical example.

[The black hole mass–stellar velocity dispersion correlation: bulges versus pseudo-bulges](https://doi.org/10.1111/j.1365-2966.2008.13195.x)

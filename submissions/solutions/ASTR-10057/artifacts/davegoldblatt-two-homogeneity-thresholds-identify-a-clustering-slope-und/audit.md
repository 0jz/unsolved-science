# Two homogeneity thresholds identify a clustering slope under a power-law model

Numerical integration of the sphere counts and finite differences of their logarithm check the two predicted crossings. The predicted ratios are 1.4766 and 1.5514, a relative difference of 5.06% measured against the first ratio. At a common 1% radius of 70.33 h⁻¹ Mpc, the predicted 0.5% radii differ by 5.26 h⁻¹ Mpc. An expected three-standard-deviation separation would require the relevant Qγ standard deviation to be about 1.75 h⁻¹ Mpc or smaller under the stated models and a Gaussian error approximation. The source’s quoted uncertainty at 1% supplies only one term of that variance. The second crossings and precision target are model calculations.

## Acceptance rule

Report the tracer selection, both crossing radii, their thresholds, and their joint covariance from survey-matched mocks. Under a power law for the sphere-averaged correlation, the ratio qγ = R(0.015)/R(0.030) = [2(γ − 0.015)/(γ − 0.030)]^(1/γ) cancels the amplitude, including a scale-independent multiplicative factor b² in ξ. Check that the model describes the integrated correlation over the radii contributing to the crossings before interpreting the ratio as a slope. Test a specified slope with Qγ = R(0.015) − qγ R(0.030), using variance Var[R(0.015)] + qγ² Var[R(0.030)] − 2qγ Cov[R(0.015), R(0.030)]. Use a directional statistic if testing isotropy as well.

Run `python3 check.py` to reproduce the numerical example.

[Probing cosmic homogeneity in the Local Universe](https://doi.org/10.1093/mnras/stad2980)

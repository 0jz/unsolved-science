# Identical gains over PD-1/PD-L1 monotherapy can yield different interaction estimates under independent action

Constructed patient-level rates use the same binary response endpoint and assessment window in both scenarios. Immunotherapy alone yields 1/5 and the combination yields 2/5 in each, an absolute gain of 1/5 and a rate ratio of 2. In scenario A, radiotherapy alone yields 1/4, so independent action predicts 1 − (4/5)(3/4) = 2/5 and the excess is zero. In scenario B, radiotherapy alone yields 1/8, so independent action predicts 1 − (4/5)(7/8) = 3/10 and the excess is 1/10. The same immunotherapy-versus-combination comparison gives no way to distinguish the scenarios. These are hypothetical population probabilities. The abstract supplies the qualitative claims, with no numerical response estimates.

## Proposed acceptance rule

Prespecify the independent-action null, target population, binary response endpoint, assessment window, and denominator. Estimate both monotherapy rates and the combination rate in comparable arms using those definitions. Require a prespecified confidence interval for the combination response minus 1 − (1 − p_IO)(1 − p_RT) to have a lower bound above zero, accounting for uncertainty in all three estimates. For a systemic-response claim, define the endpoint consistently using prespecified non-irradiated lesions. Report a positive result as excess over the specified null.

## Exact checks

- `1-(1-1/5)*(1-1/4) = 2/5`
- `1-(1-1/5)*(1-1/8) = 3/10`
- `(2/5)-(3/10) = 1/10`
- `(2/5)/(1/5) = 2`

[Publication](https://doi.org/10.1177/0300891620940382) · [Article record](https://pubmed.ncbi.nlm.nih.gov/32734832/)

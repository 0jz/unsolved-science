# The 72-patient hospital cohort description leaves OSAS incidence unidentified

Construct two hospital cohorts of 72 patients with the same fixed follow-up window, complete follow-up, and no resolution of OSAS during observation. In A, 36 patients are affected at entry and none of the 36 initially unaffected patients develop OSAS. In B, 18 are affected at entry and 18 of the 54 initially unaffected patients develop OSAS. The end-of-window prevalence is 36/72 = 1/2 in each. The incidence proportions are 0/36 = 0 in A and 18/54 = 1/3 in B. An illustrative rule that flags incidence proportions of at least 1/5 flags B only.

Under a simple independent binomial model, the largest nominal 95% Wald half-width for a proportion with n = 72 occurs at p = 1/2 and is 1.96 × sqrt(1/288), about 11.55 percentage points. At n = 24, it is about 20.00 percentage points. The latter calculation assumes an illustrative equal split across the three syndromes. These are model calculations. The excerpt supplies no OSAS numerator and no syndrome-specific sample sizes.

## Proposed acceptance rule

Require an incidence proportion to identify the new-onset count, the population at risk at entry, the follow-up window, and how incomplete follow-up was handled. Require an incidence rate to identify new onsets and person-time at risk. Classify a reported affected fraction as point or period prevalence only when its ascertainment window supports that label. Keep the hospital-treated sampling frame explicit. For a comparison, prespecify the estimand and estimate uncertainty for the contrast using the sampling and follow-up design.

## Exact checks

- `36/72 = 1/2`
- `(18+18)/72 = 1/2`
- `0/36 = 0`
- `18/54 = 1/3`
- `1/3-1/5 = 2/15`
- `(1/4)/72 = 1/288`
- `(1/4)/24 = 1/96`

[Publication](https://doi.org/10.1016/j.ijporl.2003.08.007) · [Article record](https://pubmed.ncbi.nlm.nih.gov/14662180/)

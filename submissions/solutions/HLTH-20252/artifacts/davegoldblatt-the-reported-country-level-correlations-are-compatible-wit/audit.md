# The reported country-level correlations are compatible with either a causal animal-fat effect or a shared non-dietary factor

Constructed example with centered, mutually independent variables Z, e1, e2 and e3. Their variances are 1, 1, 1/4 and 1/4 respectively. Set measured fat supply F = Z + e1, colon mortality C = Z + e2 and breast cancer mortality B = Z + e3. The three pairwise covariances are 1. Thus corr(F,B)² = 2/5, corr(C,B) = 4/5, and the slope of B on F is 1/2. Regressing B on both F and C gives slopes 1/6 and 2/3 respectively, with residual variance 5/12.

For an illustrative sample of 47 independent countries whose sample covariances equal those specified, the conventional simple-regression t statistic for F is √30 = 5.48. In the two-predictor regression the t statistics are √3.52 = 1.88 for F and √35.2 = 5.93 for C. Only C crosses the conventional two-sided 5% threshold in that regression. These are constructed sample calculations. The abstract supplies no such statistics.

In one world Z is actual animal-fat intake, which affects both mortality rates, and F measures intake with error. In another, Z is a non-dietary country factor that affects fat supply and both mortality rates, with no causal effect of dietary fat on mortality. Using the same distributions in the equations gives identical observations of F, C and B. This reproduces the qualitative change in fat significance alongside one co-outcome. It does not reconstruct the paper's full regression, which also names prostate cancer mortality and total energy.

## Proposed acceptance rule

For a descriptive benchmark, specify the country-period observations, mortality-rate definitions, dietary measure, adjustment variables and handling of repeated observations. Report the fat coefficient and uncertainty before and after adjustment for total energy and the other cancer mortality rates. For a causal claim, state what additional evidence or identifying assumption distinguishes dietary exposure from a shared country-level cause, and how that assumption can be challenged.

## Exact checks

- `1/(2*5/4) = 2/5`
- `(5/4-1)/(2*5/4-1) = 1/6`
- `(2-1)/(2*5/4-1) = 2/3`
- `5/4-1/6-2/3 = 5/12`
- `45*(2/5)/(1-2/5) = 30`
- `44*(1/6)^2*(2-4/5)/(5/12) = 3.52`
- `44*(2/3)^2*(5/4-1/2)/(5/12) = 35.2`

[Publication](https://doi.org/10.1097/00008469-200610000-00006) · [Article record](https://pubmed.ncbi.nlm.nih.gov/16912570/)

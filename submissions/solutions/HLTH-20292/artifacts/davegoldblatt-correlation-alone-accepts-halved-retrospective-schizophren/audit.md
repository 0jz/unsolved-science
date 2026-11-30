# Correlation alone accepts halved retrospective schizophrenia symptom counts and rejects a zero-mean-error example

The constructed reference counts are 2, 4, 6, and 8. Instrument A returns 1, 2, 3, and 4. Its mean is 2.5 against the reference mean of 5, so its mean signed error is −2.5. Because each result is exactly half the reference count, Pearson r = 1. Instrument B returns 4, 2, 8, and 6. Its signed errors are 2, −2, 2, and −2, giving mean signed error zero. Its centered dot product with the reference counts is 12, and both centered sums of squares are 20, giving r = 12/20 = 0.6.

On this fixed set, the illustrative cutoff r ≥ 0.8 passes A and fails B. The illustrative analytical cutoff |mean signed error| ≤ 1 fails A and passes B. B's individual errors are still two symptoms in magnitude. This example tests the analytical screen. The counts contain no episode-level matches and supply no estimate of the study's effect size or of agreement at different recall intervals.

## Proposed acceptance rule

For the analytical screen, pair retrospective and contemporaneously recorded symptom counts for the same patient and period. Prespecify a margin for the mean signed difference and report the paired errors so readers can inspect cancellation. For validation on observed data, prespecify recall-interval strata, report mean signed differences with confidence intervals and limits of agreement, and account for repeated observations within patients. Where episodes can be matched, report recall sensitivity as the fraction of contemporaneously documented episodes recalled. Prespecify separate acceptance thresholds for mean bias and episode sensitivity, and have expert reviewers assess whether the paired observations measure the same symptoms and periods.

## Exact checks

- `(2+4+6+8)/4 = 5`
- `(1+2+3+4)/4 = 5/2`
- `(4+2+8+6)/4 = 5`
- `((-1)+(-2)+(-3)+(-4))/4 = -5/2`
- `(2-2+2-2)/4 = 0`
- `(-3)*(-1)+(-1)*(-3)+1*3+3*1 = 12`
- `9+1+1+9 = 20`
- `1+9+9+1 = 20`
- `12/20 = 3/5`

[Publication](https://doi.org/10.1007/bf02189545) · [Article record](https://pubmed.ncbi.nlm.nih.gov/1829008/)

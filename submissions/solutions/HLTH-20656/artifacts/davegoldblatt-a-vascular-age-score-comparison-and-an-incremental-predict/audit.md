# A vascular-age score comparison and an incremental prediction test give different verdicts

Constructed cohort 1 (head-to-head win without arterial data): four people, aged 50, 50, 70, 70, with one incident AF case in each age pair. Age alone gives concordance (1/2 + 0 + 1 + 1/2)/4 = 1/2. Define a 'vascular age' as age plus 20 for people with a risk-factor flag that coincides with the cases, and age minus 20 otherwise. Cases score 70 and 90, non-cases 30 and 50, so concordance is 1. The score beats age, yet nothing arterial was measured.

Constructed cohort 2 (head-to-head loss despite real added value): non-cases with (age, gap) of (40, +35), (40, −35), (60, −35); cases with (60, +35), (80, −35), (80, +35). Age alone gives concordance (1 + 1 + 1/2 + 3 + 3)/9 = 17/18. Vascular age as age plus gap gives case scores 95, 45, 115 against non-case scores 75, 5, 25, so concordance is 8/9, lower than age. In these six observations, the gap separates the case from the non-case at age 60. A nested score of age plus one tenth of the gap gives 63.5, 76.5, 83.5 for cases against 43.5, 36.5, 56.5 for non-cases, which is perfect concordance. The predetermined one-tenth weight gives a different ranking on the constructed observations. Validation in patients would require an independent evaluation sample.

Source locator: question 2 in the abstract and its concluding statement on prediction of AF incidence. Scope limit: all numbers are constructed to show the logical failure; they say nothing about the true incremental value of any arterial index, which the abstract summarises only qualitatively.

## Proposed acceptance rule

State which question the benchmark scores. For a stand-alone head-to-head comparison, declare and compare both scores on the same held-out incidents. For an incremental-value claim, compare nested predictors using a common baseline and a declared additional arterial measure, list the score inputs, fit weights on training observations, and report held-out discrimination. The constructed gap example tests the distinction without estimating performance in patients.

## Exact checks

- `(1/2+0+1+1/2)/4 = 1/2`
- `(1+1+1/2+3+3)/9 = 17/18`
- `(3+2+3)/9 = 8/9`

[Publication](https://doi.org/10.3390/jcm13051207)

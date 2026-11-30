# A two-year lag distinguishes two constructed cancer-incidence cohorts with the same unlagged risk ratio

In both constructed cohorts, follow 4,950 active and 5,050 inactive adults for up to 10 years with complete case ascertainment and no competing events. The lagged analysis counts diagnoses after year 2 among those without a diagnosis through year 2.

In cohort A, 200 adults have undiagnosed cancer at baseline, and all are diagnosed by year 2. Of those 200, 50 are active and 150 inactive. The other 9,800 adults are split equally by activity, with 150 later diagnoses in each group. Activity has no causal effect by construction. The unlagged risk ratio is (200/4950)/(300/5050) = 202/297. The lagged ratio is (150/4900)/(150/4900) = 1.

In cohort B, activity is assigned independently of baseline disease. Set the early diagnosis probabilities under active and inactive assignment to 50/4950 and 75/5050, respectively, and the later probabilities among those still at risk to 150/4900 and 225/4975. Both probabilities are lower under active assignment. In a realization with those exact event counts, the unlagged ratio is again 202/297, and the lagged ratio is (150/4900)/(225/4975) = 199/294.

With a prespecified pass threshold of a risk ratio below 4/5, the unlagged comparator passes both cohorts and classifies one correctly. The lagged rule passes only cohort B and classifies both correctly. This is a synthetic incidence result. The excerpt supplies neither these measurements nor a public benchmark comparison.

## Proposed acceptance rule

For this synthetic benchmark, prespecify the lag, the population at risk at the lag boundary, and the decision threshold. Score the lagged incidence rule and the unlagged comparator against the known data-generating mechanism. Treat lagging as a sensitivity analysis when interpreting observational data. Report randomized findings by their documented outcomes and assign endpoint priority only when the trial documentation establishes it.

## Exact checks

- `(200/4950)/(300/5050) = 202/297`
- `(150/4900)/(150/4900) = 1`
- `(150/4900)/(225/4975) = 199/294`
- `202/297<4/5 = true`
- `1<4/5 = false`
- `199/294<4/5 = true`
- `2/2-1/2 = 1/2`

[Publication](https://doi.org/10.1016/j.trecan.2026.10.003) · [Article record](https://pubmed.ncbi.nlm.nih.gov/42957523/)

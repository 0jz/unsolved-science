# A single-arm omalizumab withdrawal cohort cannot identify the effect of withdrawal versus continuation at a fixed treatment duration

In two constructed worlds, the same 100 eligible patients with severe allergic asthma have reached a prespecified duration of omalizumab treatment. All 100 withdraw and have complete one-year follow-up. In both worlds, 60 of 100 are exacerbation-free under withdrawal. The estimand is the percentage exacerbation-free under withdrawal minus the percentage under continuation over that year in the same eligible population.

In World A, 60 patients would be exacerbation-free under either strategy, and 40 under neither. The difference is 60/100 - 60/100 = 0. In World B, 60 would be exacerbation-free under either strategy, 25 only under continuation, and 15 under neither. The difference is 60/100 - 85/100 = -25 percentage points. A single-arm rule that passes a withdrawal result whenever more than half the cohort is exacerbation-free passes both worlds. The identical observed outcome leaves the effect unresolved.

The abstract supplies the unresolved duration question. The counts, outcome window and rule are constructed to illustrate identification at one decision point and provide no estimate for an actual population.

## Proposed acceptance rule

For a causal claim about withdrawal versus continuation, state the prior treatment duration, eligibility criteria at the decision point, two strategies, outcome, follow-up window and effect measure. Define the denominator for each strategy and prespecify how missing outcomes and departures from assigned treatment will be handled. A concurrent randomized comparison can identify the effect of assignment under its stated analysis assumptions. A different design must explain how it identifies the same effect, state its assumptions and assess their sensitivity. Use a prespecified noninferiority margin when the claim is specifically one of noninferiority. Limit the conclusion to the eligible population at the stated decision point and the outcome window studied.

## Exact checks

- `60/100 = 3/5`
- `60+40 = 100`
- `60+25+15 = 100`
- `(60-60)/100 = 0`
- `(60-85)/100 = -1/4`

[Publication](https://doi.org/10.1159/000360771) · [Article record](https://pubmed.ncbi.nlm.nih.gov/24818580/)

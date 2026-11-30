# Prodromal symptom timing can be identical under peripheral-origin spread and independent multifocal onset

Consider a constructed cohort restricted to eventual PD diagnoses with recorded hyposmia onset and diagnosis ages. Model S assigns peripheral symptom onset at age 50 or 52 with equal probability. It then gives a lag to diagnosis of 12 or 14 years after onset at 50, and 10 or 12 years after onset at 52, with equal probability within each onset age. Model M assigns the same peripheral onset ages and independently assigns a diagnosis age of 62 or 64 through a separate central process, again with equal probabilities. Each model assigns probability 1/4 to each observed age pair (50,62), (50,64), (52,62), and (52,64). Both therefore predict lead times of 10, 12, and 14 years with probabilities 1/4, 1/2, and 1/4. The total variation distance is zero and the likelihood ratio for any of the four observable pairs is 1. Even the complete joint timing distribution cannot distinguish these two specified models. The probabilities describe the constructed cohort only.

## Proposed acceptance rule

For every origin comparison, prespecify cohort eligibility, the denominator, observation and diagnosis rules, handling of missing onset ages, and the observable distribution under each candidate model. In stage one, apply a prespecified distributional separation criterion over the stated range of admissible model parameters. For discrete timing data, total variation distance is one possible criterion. Equal predicted distributions fail any positive separation requirement. In stage two, require a prespecified predictive advantage with uncertainty on independent observations before crediting a claim that one model outperforms the specified alternative. Apply both comparisons to a claim favoring the source's mixed proposal over the two pure alternatives, using explicit predictions for a model with both multifocal origin and subsequent spread.

## Exact checks

- `1/2*1/2 = 1/4`
- `62-52 = 10`
- `62-50 = 12`
- `64-52 = 12`
- `64-50 = 14`
- `1/4+1/4 = 1/2`
- `(1/4)/(1/4) = 1`
- `(1/2)*4*(1/4-1/4) = 0`

[Publication](https://doi.org/10.1136/jmedgenet-2019-106210)

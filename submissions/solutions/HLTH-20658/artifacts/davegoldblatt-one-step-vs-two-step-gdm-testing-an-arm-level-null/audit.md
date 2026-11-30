# One-step vs two-step GDM testing: an arm-level null is diluted by the discordant fraction and does not identify benefit in the extra-diagnosed women

Source locator: the paragraph on diagnosis, which contrasts the 75 g one-step procedure with the 50 g challenge followed by 100 g OGTT, and reports the randomised comparison. The commentary gives no prevalence figures, so the following inputs are constructed for illustration: prevalence 16% under one-step and 8% under two-step, with the two-step positives nested in the one-step positives, so d = 8% of screened women; LGA risk of 20% in untreated discordant women.

Counterexample A (constructed): treatment has no effect in discordant women, and the arm-level LGA difference is 0. Counterexample B (constructed): treatment halves their LGA risk from 20% to 10%, and the arm-level difference is 0.08 * 0.10 = 0.008, i.e. 0.8 percentage points. With an overall LGA rate near 9% (constructed), detecting 0.8 points at conventional power needs on the order of 20,000 women per arm, so a trial far smaller than that reports 'no difference' in both worlds. Conversely, an arm-level interval of plus or minus 1 point maps to plus or minus 12.5 points in the discordant subgroup when d = 8%.

Scope limit: this is an identifiability argument about the strategy-level design named in the commentary, with constructed numbers. It does not assert that the cited trial was underpowered for its own primary question, nor that either strategy is preferable. Imperfect nesting or non-adherence to the assigned test would change d but not the scaling logic.

## Proposed acceptance rule

Accept an equivalence or superiority claim between testing strategies only if it reports (a) the discordant fraction d, meaning the share of screened women whose diagnosis differs between strategies, and (b) the arm-level confidence interval divided by d as the implied bound on the effect in discordant women, compared against a prespecified margin for that subgroup. Because each woman in a strategy-randomised trial receives only one test, d is not observed directly. It is estimated as the between-arm difference in diagnosed prevalence, which equals the discordant share only if one strategy's positives are nested in the other's and is otherwise a lower bound on it. The submission must state that assumption, and the assumption that the strategy affects outcomes only through the diagnosis of discordant women. If the scaled interval includes the margin, the result is classified as inconclusive for the discordant subgroup, not as evidence of no benefit.

## Exact checks

- `((16-8)/100)*((20-10)/100) = 1/125`
- `(1/100)/(8/100) = 1/8`

[Publication](https://doi.org/10.3390/jcm11237197) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC9741290/)

# Pooled effects in a BMI-defined group can reverse treatment rankings when the eating-pattern mix changes and stratum effects cross

Constructed illustration, not source data. Use two of the patterns the paper names, binge eating and night eating, and express effects as kilograms lost at follow-up. Intervention X yields 6 in the binge-pattern stratum and 0 in the night-pattern stratum. Intervention Y yields 1 and 4 respectively. Cohort 1 is three-quarters binge pattern and one-quarter night pattern. The pooled effects are (3/4)*6 + (1/4)*0 = 9/2 for X and (3/4)*1 + (1/4)*4 = 7/4 for Y, so X wins clearly. Cohort 2 has the reverse mix. The pooled effects are (1/4)*6 + (3/4)*0 = 3/2 for X and (1/4)*1 + (3/4)*4 = 13/4 for Y, so Y wins. With a pass threshold of 2 kg, X passes in cohort 1 and fails in cohort 2, while Y does the opposite.

Nothing about either intervention differs between the cohorts. Only the unreported mix of eating patterns inside the same BMI-defined category changes. The stratum-specific effects are stable and would give a consistent answer in both cohorts, which is why the acceptance rule asks for them or for standardisation to a fixed mix.

Source locator: the paragraph on heterogeneity of the obese population, covering the early description of distinct eating patterns and the criticism of BMI-only group definitions. Scope limit: the effect sizes and mixes are invented to show a ranking reversal. The paper gives no stratum-specific estimates, and nothing here indicates which intervention suits which pattern.

## Proposed acceptance rule

Accept a comparative or threshold claim only if the submission reports the validation cohort's composition by pre-declared eating-pattern strata and gives stratum-specific effects, or standardises the pooled effect to a reference mix declared in advance. A claim based on a pooled effect in a BMI-defined group without composition data is classified as mix-dependent and cannot be used to rank interventions. In line with the paper's emphasis on maintenance, the effect must also be read at a stated follow-up after the programme ends.

## Exact checks

- `(3/4)*6+(1/4)*0 = 9/2`
- `(3/4)*1+(1/4)*4 = 7/4`
- `(1/4)*6+(3/4)*0 = 3/2`
- `(1/4)*1+(3/4)*4 = 13/4`

[Publication](https://doi.org/10.3389/fpsyg.2017.00388) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC5348520/)

A separate audit addresses the absence of a specified test. This example holds the within-pattern effects fixed and varies cohort composition to test whether the pooled ranking is identifiable. [Related submission](https://github.com/Okidoki9903/unsolved-science/pull/1854).

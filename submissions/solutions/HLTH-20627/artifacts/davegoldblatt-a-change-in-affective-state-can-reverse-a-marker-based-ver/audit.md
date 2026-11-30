# A change in affective state can reverse a marker-based verdict on lithium inhibition of GSK-3β

Construct a model with 100 total enzyme units in which only unphosphorylated units are active and each contributes one activity unit. Set untreated phosphorylated levels to 20 in euthymia and 33.6 in depression, using 1.68 as an illustrative state multiplier. These are assumptions for the counterexample, not measurements in the abstract.

In the first case, lithium raises the euthymic phosphorylated level from 20 to 26. At fixed state, activity falls from 80 to 74, so lithium truly inhibits activity in this model. If the untreated sample is instead taken during depression and the exposed sample during euthymia, measured activity goes from 66.4 to 74. The unmatched comparison gives the wrong sign. In the second case, give lithium zero effect in either state and sample during euthymia before exposure and depression afterward. Activity goes from 80 to 66.4, producing an apparent inhibition entirely due to the state change. The study reports no such lithium effects or individual trajectories.

## Proposed acceptance rule

To evaluate an inhibition claim, identify the human population, lithium exposure contrast, sampling times, affective states, and activity measurement. If phosphorylation is used as a proxy, establish how its site, normalization, and direction relate to activity. Specify how the design or analysis distinguishes exposure from state changes and other differences between comparison groups. Interpret the estimate against the null for its documented scale.

## Exact checks

- `60+11+23+87 = 181`
- `20*168/100 = 168/5`
- `100-20 = 80`
- `100-26 = 74`
- `100-168/5 = 332/5`
- `74-80 = -6`
- `74-332/5 = 38/5`
- `332/5-80 = -68/5`

[Publication](https://doi.org/10.1111/bdi.12414) · [Article record](https://pubmed.ncbi.nlm.nih.gov/27440170/) · [Article record](https://pubmed.ncbi.nlm.nih.gov/27325150/)

# Classifying post-transplant maintenance by eventual receipt can create an apparent relapse benefit under zero treatment effect

Both examples assume zero treatment effect, no deaths or censoring, and complete outcome ascertainment. In the first, 30 of 100 transplant recipients relapse before day 60. Of the remaining 70, 35 start maintenance and 35 do not. Seven in each group relapse afterward. Eventual-receipt groups measured from transplant give a nonrecipient-minus-recipient risk difference of 37/65−7/35=24/65. Among the 70 eligible at day 60, the difference is zero.

In the second, 50 of 100 relapse before day 120. Of the remaining 50, 25 start and 25 do not. Five in each group relapse afterward. Eventual-receipt grouping gives 55/75−5/25=8/15. Among the 50 eligible at day 120, the difference is again zero. The post-landmark risks are 20% in every arm. These tables isolate a scoring failure and supply no estimate of maintenance efficacy in the reviewed studies.

## Proposed acceptance rule

Specify eligibility, time zero, the exposure rule, and the relapse-risk horizon. For a randomized comparison, analyze by assigned group from randomization. For a landmark comparison, restrict both groups to patients eligible at that landmark and state that the result applies to those survivors. For staggered initiation, represent pre-initiation time as unexposed and address differences affecting initiation and outcome. Account for pre-landmark relapses and deaths in the starting cohort without retrospectively assigning them to a treatment arm. A method targeting the post-landmark contrast should recover zero on the exact tables below. For stochastic simulations, prespecify a tolerance for average bias across replicates.

## Exact checks

- `7/35 = 1/5`
- `30+7 = 37`
- `30+35 = 65`
- `37/65-7/35 = 24/65`
- `50+5 = 55`
- `50+25 = 75`
- `55/75-5/25 = 8/15`

[Publication](https://doi.org/10.3390/cancers18213487) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC13762055/)

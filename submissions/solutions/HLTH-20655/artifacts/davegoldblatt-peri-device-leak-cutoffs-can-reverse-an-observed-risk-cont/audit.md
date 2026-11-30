# Peri-device leak cutoffs can reverse an observed risk contrast, while cohort size changes its precision

Constructed complete-follow-up cohort with one implant per patient and one common binary outcome. There are 120 events among 6000 patients without a leak, 116 among 3800 with a small leak, and 4 among 200 with a large leak. For large leak versus everyone else the risk ratio is (4/200)/(236/9800) = 49/59 ≈ 0.83. For any leak versus none it is (120/4000)/(120/6000) = 3/2. The point estimates lie on opposite sides of one because the definitions move 3800 patients between comparison groups. Four events in the large-leak group do not establish a protective association.

For the any-leak contrast, the uncorrected pooled two-proportion z statistic is about 3.20. With 12/400 versus 12/600 it is about 1.01. Both examples have observed risks of 3% and 2%. They give different decisions under a two-sided 5% z test while preserving the estimated risk ratio.

The cutoff also matters for the literal device-design question. In a separate constructed comparison of 100 assessed implants per design, A has 19 small leaks and one large leak, while B has five small and five large. A has fewer large leaks (1% versus 5%) and more leaks of any size (20% versus 10%). All counts, definitions and test results here are illustrative. The abstract attributes none of them to a device or study.

## Proposed acceptance rule

For a device comparison, prespecify the leak definition, imaging method and assessment time, and report the number assessed in each device group. For a leak–outcome association, also define the patient event and follow-up window, report patients and events by leak stratum, and give the prespecified contrast with an uncertainty interval. When both any-leak and size-threshold analyses are presented, identify the reference group for each and report how the conclusion changes. Interpret each contrast at its stated cutoff.

## Exact checks

- `4/200 = 1/50`
- `(116+120)/(3800+6000) = 59/2450`
- `(1/50)/(59/2450) = 49/59`
- `(116+4)/(3800+200) = 3/100`
- `120/6000 = 1/50`
- `(3/100)/(1/50) = 3/2`
- `(12/400)/(12/600) = 3/2`
- `(19+1)/100 = 1/5`
- `(5+5)/100 = 1/10`

[Publication](https://doi.org/10.3390/surgeries6010015)

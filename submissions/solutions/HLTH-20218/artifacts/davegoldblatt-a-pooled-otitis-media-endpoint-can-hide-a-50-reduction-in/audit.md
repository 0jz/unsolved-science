# A pooled otitis media endpoint can hide a 50% reduction in AOM

Synthetic example. At one assessment, assign each child to exactly one category: AOM, OME, CSOM, or no OM. Each group contains 100 children. The control group has 30 AOM, 40 OME, and 0 CSOM. A comparison group has 15 AOM, 55 OME, and 0 CSOM. Pooled OM prevalence is 70% in both groups, while AOM prevalence falls from 30% to 15%, a 50% relative reduction.

In a second comparison with the same control, a group of 100 has 20 AOM, 35 OME, and 5 CSOM. Pooled OM prevalence falls from 70% to 60%, while CSOM prevalence rises from 0% to 5%. These counts illustrate endpoint behavior in hypothetical groups.

## Proposed acceptance rule

Before screening, specify the target subtype, population denominator, assessment time, and classification rules. Use the same definitions for both validation stages. Report counts and denominators for each subtype alongside any pooled result. Evaluate a target-subtype claim against its prespecified criterion and any prespecified worsening margins for the other subtypes.

## Exact checks

- `(30+40+0)/100 = 7/10`
- `(15+55+0)/100 = 7/10`
- `1-(15/100)/(30/100) = 1/2`
- `(20+35+5)/100-(30+40+0)/100 = -1/10`
- `5/100-0/100 = 1/20`

[Publication](https://doi.org/10.1080/14712598.2020.1740677) · [Article record](https://pubmed.ncbi.nlm.nih.gov/32178551/)

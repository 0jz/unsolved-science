# Disease-activity imbalance can reverse crude pregnancy outcome rankings, and co-prescribing can prevent separate attribution

Constructed data for 100 pregnancies in one hypothetical indication with the same co-medication pattern and outcome window. In the severe stratum, A has 11 adverse outcomes among 40 pregnancies (27.5%) and B has 3 among 10 (30%). In the mild stratum, A has 1 among 10 (10%) and B has 5 among 40 (12.5%). A has a 2.5-percentage-point lower observed risk in each stratum. Pooled across strata, A has 12/50 (24%) and B has 8/50 (16%), so A has an 8-percentage-point higher crude risk and the crude risk ratio is 1.5. A crude-rate benchmark ranks A worse, while every within-stratum comparison ranks A better.

In a second constructed dataset, the only observed treatment patterns are C plus a corticosteroid and neither drug. The two exposure indicators are identical. An explanation attributing a given between-group contrast entirely to C and one attributing it entirely to the corticosteroid fit these treatment patterns equally well. A corticosteroid-only group would supply a comparison for the incremental contribution of C, provided the groups were otherwise comparable.

## Proposed acceptance rule

Prespecify the eligible pregnancy population, the treatment comparison, the outcome window, and the pregnancy denominator. For comparative causal estimates, define how indication, disease activity at an appropriate pre-exposure time, and co-medication will be handled. Report stratum-specific counts and risks, or standardized risks for a declared common population, together with the causal assumptions and overlap supporting the comparison. Where both agents are always observed together or absent together in the relevant population, limit the estimable comparison to the joint regimen versus neither, subject to the assumptions for that comparison. Label crude pooled risks as descriptive.

## Exact checks

- `40+10 = 50`
- `10+40 = 50`
- `11/40-3/10 = -1/40`
- `1/10-5/40 = -1/40`
- `(11+1)/50 = 6/25`
- `(3+5)/50 = 4/25`
- `12/50-8/50 = 2/25`
- `(12/50)/(8/50) = 3/2`

[Publication](https://doi.org/10.1080/17512433.2021.1968831) · [Article record](https://pubmed.ncbi.nlm.nih.gov/34402354/)

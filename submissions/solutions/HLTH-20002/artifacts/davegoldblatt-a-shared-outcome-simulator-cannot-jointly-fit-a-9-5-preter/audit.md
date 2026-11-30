# A shared-outcome simulator cannot jointly fit a 9.5% preterm fraction, a 25–35-fold death risk and a death share at or below 70%

Treating the rounded count and rate as exact inputs for the same annual cohort gives 15,000,000/(19/200) = 3,000,000,000/19, about 157.9 million births. The excerpt supplies no independent annual total against which to reject that result. For a separate constructed mortality check, take 19 preterm and 181 comparison births per 200, with the same death endpoint in both groups. At risk ratio 25, the preterm fraction of deaths is 475/656. At 35 it is 665/846. Even the lower fraction exceeds 7/10 by 79/3280, about 2.4 percentage points. A verifier checking three independently entered outputs could accept the tuple (0.095, 25, 0.70) against three exact targets. A verifier deriving all three from one outcome table must reject that tuple. This tests simulator consistency and makes no finding that the review's separately worded measurements conflict.

## Proposed acceptance rule

For each claimed calibration target, specify the population, counting unit, period, outcome and denominator. For a joint count and rate, report the implied cohort size. For a joint group fraction p, risk ratio R and fraction of deaths in the group, check the identity pR/(pR + 1 − p) using the same cohort, outcome window and complementary groups. Declare rounding tolerances before scoring. Score figures with different definitions separately and leave a joint claim unverified when the necessary definitions are missing.

## Exact checks

- `15000000/(19/200) = 3000000000/19`
- `(19/200*25)/(19/200*25+181/200) = 475/656`
- `(19/200*35)/(19/200*35+181/200) = 665/846`
- `475/656-7/10 = 79/3280`

[Publication](https://doi.org/10.25207/1608-6228-2020-27-4-27-37)

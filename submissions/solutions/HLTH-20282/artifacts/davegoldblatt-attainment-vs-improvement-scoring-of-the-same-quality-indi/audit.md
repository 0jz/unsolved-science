# Attainment vs improvement scoring of the same quality indicator reverses which organization passes

Constructed example. In each period, each hospital has 100 eligible cases. The number meeting the standard rises from 70 to 85 at A and from 88 to 90 at B. Attainment requires at least 88% in the second period, so only A fails. Improvement requires a gain of at least 5 percentage points, so only B fails.

A candidate method flags only A. A fixed comparator flags both hospitals. Score each by the fraction of hospitals correctly labeled. Under attainment the candidate scores 2/2 and the comparator 1/2. Under improvement the candidate scores 0/2 and the comparator 1/2. The candidate's advantage changes from +1/2 to −1/2. These data and the comparator are synthetic. This example tests the scoring rule and establishes no result against a public baseline.

## Proposed acceptance rule

Before scoring, specify the indicator numerator, eligible denominator, measurement periods, management level, reference-label rule, benchmark metric, and baseline. Apply the same metric and reference labels to both methods. If both attainment and improvement are evaluated, identify the primary rule in advance and report performance under each.

## Exact checks

- `85-70 = 15`
- `90-88 = 2`
- `2/2-1/2 = 1/2`
- `0/2-1/2 = -1/2`

[Publication](https://doi.org/10.21638/11701/spbu11.2018.108)

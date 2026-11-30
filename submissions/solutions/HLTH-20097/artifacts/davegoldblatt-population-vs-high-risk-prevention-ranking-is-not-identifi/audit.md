# Population-vs-high-risk prevention ranking is not identified by aggregate incidence: with constructed effects of 1/5 and 1/2 it flips at a 2/5 case share

Constructed illustration, not source data. Take 1000 people, a population strategy that cuts everyone's risk by one fifth, and a high-risk strategy that halves risk in a perfectly identified high-risk tenth. In Population A the 100 high-risk people have 20% risk and the other 900 have 5%: expected cases are 65, the population strategy averts 13 and the high-risk strategy averts 10. In Population B the 100 high-risk people have 47% risk and the other 900 have 2%: expected cases are again 65 and the population strategy again averts 13, but the high-risk strategy averts 23.5. Size, incidence and both effect parameters are the same, yet the ranking is opposite.

In general the high-risk strategy wins exactly when the high-risk stratum's share of expected cases exceeds (1/5)/(1/2) = 2/5. That share is 20/65 = 4/13 in A (below) and 47/65 in B (above). The quantity that decides the comparison is therefore a distributional input a benchmark author is free to pick.

Source locator: the paragraph on traditional public health practice's reliance on data and epidemiology, where the population strategy and high-risk approach are contrasted. Scope limit: the editorial gives no numbers, so all figures are constructed. The example assumes perfect identification and full uptake in the targeted stratum and ignores cost, which would shift the crossover but not remove the dependence on the risk distribution.

## Proposed acceptance rule

Accept a prevention-strategy simulation only if it (a) fixes and discloses the risk-stratum sizes and stratum-specific baseline risks before scoring, (b) reports the share of expected cases arising in the targeted stratum, (c) reports the crossover share (population-wide relative reduction divided by targeted relative reduction), and (d) shows the ranking on at least one pre-declared distribution on each side of the crossover. Reject claims that state a winner from overall incidence and effect sizes alone.

## Exact checks

- `100*(1/5)+900*(1/20) = 65`
- `100*(47/100)+900*(1/50) = 65`
- `65*(1/5) = 13`
- `100*(1/5)*(1/2) = 10`
- `100*(47/100)*(1/2) = 47/2`
- `(1/5)/(1/2) = 2/5`
- `20/65 = 4/13`

[Publication](https://doi.org/10.3389/fpubh.2015.00029) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC4332160/)

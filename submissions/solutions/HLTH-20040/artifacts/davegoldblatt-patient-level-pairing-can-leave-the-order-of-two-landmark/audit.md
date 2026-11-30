# Patient-level pairing can leave the order of two landmark detectors unresolved at 2 mm

Construct 100 independent test patients with 19 scored landmarks each. Within each patient let each method detect either all 19 within 2 mm or none. In the constructed population the probabilities for both methods succeeding, A alone, B alone and neither are 0.68, 0.01, 0.03 and 0.28. Population rates are therefore 69% for A and 71% for B. A possible sample has patient counts 68, 3, 1 and 28 in those four categories. Observed rates are 71% for A and 69% for B, reversing the order and which method exceeds 70%. Only four independent patient pairs disagree. Under the null that either method is equally likely to win a discordant pair, the exact two-sided sign-test probability is 10/16 = 5/8. The 19 landmarks, perfect within-patient clustering and all rates in this example are constructed. The example makes no claim about the actual challenge ranking.

## Proposed acceptance rule

Report the held-out patient count, the eligible landmark denominator and the detection rate at 2 mm. For a population ranking, estimate the paired rate difference and its uncertainty, keeping each patient's landmarks and both methods' predictions together when resampling. If the benchmark separately adopts a minimum rate, declare it and its uncertainty rule in advance. Treat 70% in the abstract as a reported result.

## Exact checks

- `(68+1)/100 = 69/100`
- `(68+3)/100 = 71/100`
- `(68*19+3*19)/(100*19) = 71/100`
- `(68*19+1*19)/(100*19) = 69/100`
- `2*(1+4)/16 = 5/8`

[Publication](https://doi.org/10.1109/tmi.2015.2412951) · [Article record](https://pubmed.ncbi.nlm.nih.gov/25794388/)

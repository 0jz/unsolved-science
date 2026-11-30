# Single-sub-challenge scoring is gameable for organ banking: equal mean rewarming rate hides non-uniformity, and an ice-only metric reverses the composite ranking

Constructed counterexample 1 (rate versus uniformity). Two simulated specimens are each summarised by two regions. Specimen 1 warms at 50 and 50 units per minute, and Specimen 2 at 90 and 10. Both have a mean rate of 50, so a mean-rate benchmark scores them as tied. The between-region difference is 0 in the first and 80 in the second. The source names rapidity and uniformity as a joint need and lists thermo-mechanical stress as a separate challenge, so the tie is a scoring failure, not a matter of taste.

Constructed counterexample 2 (component versus joint ranking). Assume, purely for illustration, that the pass fractions for ice damage and for cryoprotectant toxicity multiply and the other modes are held at 1. Baseline: 1/2 and 4/5, joint 2/5. Candidate A: ice 9/10 but toxicity 2/5, joint 9/25. Candidate B: ice 3/5 and toxicity 4/5, joint 12/25. On the ice metric the ranking is A, then B, then baseline. On the joint outcome it is B, then baseline, then A. So A beats the public baseline under an ice-only criterion while being worse than the baseline overall, and the accept/reject decision for A flips with the scoring rule.

Locator: abstract, the sentence enumerating the remaining scientific sub-challenges. Scope limit: all numbers are constructed, and the multiplicative independence assumption is mine, not the source's. The example concerns benchmark scoring logic only and makes no claim about actual magnitudes, materials or procedures.

## Proposed acceptance rule

Require a pre-registered score vector with one entry per sub-challenge named in the source, plus a joint endpoint. A submission beats the baseline only if the joint endpoint improves and no individual entry degrades beyond a pre-stated tolerance. For rewarming, report both a rate statistic and a spatial dispersion statistic (for example the largest between-region difference), and a rate-only result is not scoreable. Submissions addressing one sub-challenge must be labelled as component results and not ranked against whole-system baselines.

## Exact checks

- `(50+50)/2 = 50`
- `(90+10)/2 = 50`
- `90-10 = 80`
- `(1/2)*(4/5) = 2/5`
- `(9/10)*(2/5) = 9/25`
- `(3/5)*(4/5) = 12/25`

[Publication](https://doi.org/10.1016/j.cryobiol.2015.12.001) · [Article record](https://pubmed.ncbi.nlm.nih.gov/26687388/)

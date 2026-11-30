# Mean-hazard and expected-net-benefit analyses can give opposite adoption decisions

The author lists, as an open question, the value of probabilistic versus deterministic sensitivity analyses alone, and asks whether probabilistic analysis leads to different decisions. The essay frames pharmacoeconomics as the part of health economics that evaluates pharmaceuticals for market access.

Use a constructed example with undiscounted survival and utility fixed at 1 while alive in both arms, so a constant hazard h gives 1/h QALYs. The control hazard is 1/4 and gives 4 QALYs. The treatment hazard is 1/10 or 3/10 with equal probability, giving a mean hazard of 1/5. Set the incremental cost to 60,000 and the illustrative willingness-to-pay threshold to 30,000 per QALY. Adopt when the evaluated incremental net monetary benefit (INMB) is positive.

- **Mean-hazard base case.** Incremental QALYs are 5 − 4 = 1. INMB is 30,000 × 1 − 60,000 = −30,000, so reject adoption.
- **Probabilistic analysis.** Expected treatment QALYs are (10 + 10/3)/2 = 20/3, and expected incremental QALYs are 8/3. Expected INMB is 30,000 × 8/3 − 60,000 = +20,000, so adopt.
- **Individual draws.** INMB is +120,000 at hazard 1/10 and −80,000 at hazard 3/10. The probability of positive INMB is 1/2.

The convexity of 1/h makes expected survival exceed survival evaluated at the mean hazard. Here the two analyses give strictly opposite signs whenever incremental cost is strictly between 30,000 and 80,000. The probability of positive INMB records how often the draws favor adoption. The expected-INMB rule also uses the size of the gains and losses.

The reversal applies to the constructed hazard distribution, the stipulated utility and cost assumptions, and the positive-INMB adoption rule. If INMB is affine in the uncertain inputs, evaluating it at their means gives the same value as averaging it across draws. The frequency of reversals in actual health technology assessments would require separate empirical evidence.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `1/(2/10)-1/(1/4)` | `1` | `1` |
| `(1/(1/10)+1/(3/10))/2` | `20/3` | `20/3` |
| `30000*1-60000` | `-30000` | `-30000` |
| `30000*(20/3-4)-60000` | `20000` | `20000` |

### Evidence locations

- Article search phrase “value of probabilistic versus deterministic”.
- Author summary search phrase “Pharmacoeconomics is the part of health economics”.

[Catalog source](https://doi.org/10.3389/fphar.2010.00007) · [Full text](https://www.frontiersin.org/articles/10.3389/fphar.2010.00007/pdf)

# 'Beating the baseline' flips between mean-then-rank and rank-then-aggregate on the same scores

Constructed illustration. Three test cases with Dice scores. Submission A scores 9/10, 9/10 and 3/10. Baseline B scores 8/10 on all three.

Aggregate-then-rank by mean: A = 7/10 and B = 4/5, so the baseline wins. Rank-then-aggregate: A ranks first on cases 1 and 2 and second on case 3, for a mean rank of 4/3. B's mean rank is 5/3, so A wins. Median: A = 9/10 and B = 8/10, so A wins. The outputs are identical in every scheme, but the verdict changes. This makes the card's 'objectively beating' criterion non-identifiable until the scheme is fixed.

Source locator: the abstract's statement that challenge quality, transparency and interpretability are essential, and its focus on design, execution and interpretation issues. Scope: this is a scoring and identifiability result only. The specific recommendations in the full text are not reproduced here.

## Proposed acceptance rule

Before submissions open, specify the test-case set, per-case metric, aggregation order, summary statistic, and tie rule. Require a strict win under the prespecified rule. Report outcomes under mean score, mean per-case rank, and median score, and label any reversal as scheme-dependent. Report the strict-win frequency under the primary rule using paired bootstrap resampling of test cases with a fixed seed and a stated number of replicates.

## Exact checks

- `(9/10+9/10+3/10)/3 = 7/10`
- `(8/10+8/10+8/10)/3 = 4/5`
- `(1+1+2)/3 = 4/3`
- `(2+2+1)/3 = 5/3`

[Publication](https://doi.org/10.1016/j.euf.2021.05.008) · [Article record](https://pubmed.ncbi.nlm.nih.gov/34120881/)

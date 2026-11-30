# Pooled and Welch tests straddle 0.05, and identical pancreatitis summaries allow different specificity

The reported means differ by 1.80. Welch’s squared standard error is 1.94²/15 + 2.22²/9 = 22458/28125, giving t ≈ 2.014 on 15.19 degrees of freedom and two-sided p ≈ 0.062. The pooled variance is (14 × 1.94² + 8 × 2.22²)/22 ≈ 4.18716. Its squared standard error is that variance times 8/45, giving t ≈ 2.086 on 22 degrees of freedom and two-sided p ≈ 0.049. These calculations do not identify the original test.

Construct pancreatitis sample A with eight values at 2.10 and one at 8.76. Construct sample B with four values at 0.62, one at 2.84 and four at 5.06. Both have n = 9, mean 2.84 and sample SD 2.22. B is symmetric. At an illustrative cutoff that classifies DAR ≥ 4 as positive, A has specificity 8/9 and B has specificity 5/9. These samples match the reported pancreatitis moments. They do not reconstruct the study’s cases or estimate its actual specificity.

## Proposed acceptance rule

To reproduce the reported comparison, identify the original test and obtain the patient-level DAR values or unrounded summaries. For a threshold benchmark, predefine the cutoff, classification direction, comparator and evaluation population. Report the confusion matrix and uncertainty from the patient-level classifications. A group-mean test does not establish threshold performance.

## Exact checks

- `194*194/150000 + 222*222/90000 = 22458/28125`
- `(14*194*194 + 8*222*222)/22 = 460588/11`
- `1/15 + 1/9 = 8/45`
- `(8*210 + 876)/9 = 284`
- `(8*74*74 + 592*592)/8 = 222*222`
- `(4*62 + 284 + 4*506)/9 = 284`
- `(4*222*222 + 4*222*222)/8 = 222*222`

[Publication](https://doi.org/10.1007/bf00997245) · [Article record](https://pubmed.ncbi.nlm.nih.gov/7698152/)

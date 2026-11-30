# Lind's 12-sailor design: a one-arm-versus-rest randomization test has an exact p-value floor of 1/66, or 1/11 if the winning pair is chosen afterwards

The source gives the counts: 12 affected sailors split into 6 pairs, each pair receiving a different dietary intervention, with the citrus pair doing best. The number of ways to choose which 2 of 12 units form a given arm is 12*11/2 = 66. Under a null of no effect with random allocation, every allocation is equally likely. For a test of one pre-specified arm against the other ten sailors, the most extreme result (its two members holding the two best outcomes, with no ties) has one-sided probability 1/66, about 0.015; two-sided it is 2/66 = 1/33, about 0.030. No randomization test of that contrast can report less, and tied or coarse outcomes only raise the floor. If the arm is not named in advance, the event is that the top two outcomes fall in the same pair, whichever it is. Its probability is 6/66 = 1/11, about 0.091: given the best-ranked sailor, 1 of the 11 others is the partner. A contrast between two specific pairs has only 4*3/2 = 6 allocations, giving a one-sided floor of 1/6.

These floors belong to the stated contrasts, not to the design as a whole. The 12 sailors can be split into 6 unlabelled pairs in 11*9*7*5*3 = 10395 ways, so a pre-specified, label-invariant six-arm omnibus statistic can reach 1/10395 when the pairs are perfectly sorted by outcome. A p-value below 1/66 is therefore a calibration failure only when the reported test is a one-arm-versus-rest contrast.

The inference beyond the narrative is that a one-arm-versus-rest contrast in this design can at most reach nominal significance for a pre-declared arm, and cannot reach it for a post hoc winner or for any pairwise comparison. This is separate from the lack of randomization, which the paper itself flags. A benchmark that includes designs of this shape must fix the contrast and the statistic in advance and score against the floor for that contrast, or a method can look better simply by producing smaller, assumption-driven p-values.

Source locator: the paragraph on the eighteenth-century scurvy trial and the later paragraph on evaluating statistical methods by simulation and plasmode studies. Scope limit: the bounds use only the design counts and an idealised random-allocation null. The paper reports no individual outcomes, so no actual p-value for Lind's data is claimed, and the historical conclusion about citrus is not disputed.

## Proposed acceptance rule

For any benchmark task with k arms of m units, require the submission to state the contrast and the test statistic before outcomes are seen. For a one-arm-versus-rest contrast, report the exact one-sided randomization floor 1/C(km, m) for a pre-specified arm and k/C(km, m) for a post hoc best arm. For any other pre-specified statistic, report the floor computed from its own exact randomization distribution. A reported significance level below the floor of the declared contrast is scored as a calibration failure, not a win. Method comparisons are accepted only on type-I error measured against the exact permutation distribution under the null. Non-randomized allocations like Lind's are tagged as not licensing permutation inference at all.

## Exact checks

- `12*11/2 = 66`
- `6/66 = 1/11`
- `6*(1/66) = 1/11`
- `2/66 = 1/33`
- `4*3/2 = 6`
- `11*9*7*5*3 = 10395`

[Publication](https://doi.org/10.3389/fnut.2014.00006) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC4290856/)

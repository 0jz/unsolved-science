# 'Responsiveness' (biochemical) and 'regression of nodular hyperplasia' (structural) are separate endpoints; a predictor can beat baseline on one and lose on the other

In a constructed cohort of 100 patients with nodular glands on ultrasound, 60 meet a biochemical response label and 20 meet a structural regression label. All 20 are among the 60. Fixed predictions mark exactly the 60 biochemical responders positive. On the biochemical label, the predictions score 100/100 and the all-negative comparator scores 40/100. On the structural label, the predictions score (20 + 40)/100 = 60/100 and the comparator scores 80/100. Changing the label reverses the accuracy ranking. The labels and counts are synthetic, and the example tests endpoint choice only.

## Proposed acceptance rule

Predeclare each response label, its measurement and follow-up time, and the treatment regimen or regimens represented. If the claim covers biochemical and structural response, score each separately. Compare the model with the public baseline on the same held-out patients, labels, and metric. Require regimen-specific results for any claim that performance transfers across regimens.

## Exact checks

- `100/100-40/100 = 3/5`
- `(20+40)/100-80/100 = -1/5`

[Publication](https://doi.org/10.1111/1744-9987.12604) · [Article record](https://pubmed.ncbi.nlm.nih.gov/28980761/)

# Identical single-task score distributions can conceal perfect joint separation of VaD and AD

In a constructed binary comparison, half the AD group has scores (1,1) and half has (-1,-1). Half the VaD group has (1,-1) and half has (-1,1). Within each class, each task independently considered takes +1 and -1 with probability 1/2 and has mean 0. The single-task population distributions are identical, so a valid marginal test can reject only at its false-positive rate or less. The joint score given by the product of the two task scores is +1 for every AD profile and -1 for every VaD profile. With AD designated positive, all four equally likely AD–VaD profile pairs are correctly ranked, yielding population AUC 1. This construction shows that the reported kind of marginal result leaves joint performance unresolved. It supplies no estimate for the source cohort.

## Proposed acceptance rule

For a binary benchmark claim, prespecify the VaD and AD eligibility and reference-label rules, the test battery, the model-fitting procedure, and a minimum useful AUC. Assign reference labels independently of the evaluated battery. Report how VND, mixed pathology, and indeterminate cases affect eligibility and report the evaluated count in each class. Estimate AUC and its uncertainty on held-out patients, with any tuning confined to training data. A lower confidence bound above the threshold supports threshold performance for the specified procedure. An upper bound below it rules out threshold performance for that procedure in the defined population. If the interval touches or crosses the threshold, the result is inconclusive.

## Exact checks

- `(1+(-1))/2 = 0`
- `1*1 = 1`
- `(-1)*(-1) = 1`
- `1*(-1) = -1`
- `(-1)*1 = -1`
- `(1+1+1+1)/4 = 1`

[Publication](https://doi.org/10.1080/00207450590958501) · [Article record](https://pubmed.ncbi.nlm.nih.gov/16287632/)

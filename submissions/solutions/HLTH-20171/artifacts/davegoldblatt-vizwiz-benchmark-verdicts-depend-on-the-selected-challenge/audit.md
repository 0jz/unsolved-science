# VizWiz benchmark verdicts depend on the selected challenge and baseline

The abstract reports 72 teams across three challenges. At least one challenge had at least 24 teams, since each reported team participated in at least one challenge. The abstract supplies no individual track counts.

Constructed track check: a reproducible submission scores one point above track A's baseline and one point below each of tracks B and C's baselines on their respective higher-is-better metrics. The baseline rule passes it for A and fails it for B or C. Without a selected track, neither verdict is determined.

Separate constructed null model: if all 24 entrants in a hypothetical track have no true improvement and each independently has a 5% chance of a false positive, the probability of at least one is 1 − 0.95^24, about 71%. For a hypothetical family of 72 independent null tests it is 1 − 0.95^72, about 97.5%. Bonferroni thresholds for those family sizes at a 5% family-wise level are 1/480 and 1/1440. The workshop excerpt provides no evidence for the assumed error rate, independence or actual test-family size.

## Proposed acceptance rule

Classify the card under computer vision and accessibility. Require a reproducible run that declares one challenge, its evaluation split and metric, and a sourced, frozen public baseline. If statistical evidence is used to claim improvement after screening several entrants, use a valid test with family-wise error control over the actual comparisons or confirm the selected entry in one prespecified test on an untouched split.

[Publication](https://doi.org/10.1145/3560232.3560233)

Run `python3 check.py` to reproduce the worked example.

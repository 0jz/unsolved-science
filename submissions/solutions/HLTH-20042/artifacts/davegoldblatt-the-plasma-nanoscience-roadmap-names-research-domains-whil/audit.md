# The plasma-nanoscience roadmap names research domains, while the card assigns Oncology and leaves the benchmark comparator unspecified

The excerpt lists inorganic nanoparticles among the materials and thermal plasmas among the plasma types. As an illustrative task, consider prediction of mean nanoparticle diameter for a thermal-plasma case. This pairing and all values are constructed. The excerpt does not establish a dataset for the pairing or imply that every listed material is processed with every listed plasma type.

Suppose one held-out case has a reference mean diameter of 10 nm. A candidate predicts 12 nm, giving an absolute error of 2 nm. Comparator A predicts 14 nm and has an error of 4 nm, so the candidate beats A. Comparator B predicts 11 nm and has an error of 1 nm, so the same candidate loses to B. The target, observation, metric and candidate are identical in both decisions. Naming the comparator in advance makes the decision reproducible. Neither comparator is attributed to the review.

## Proposed acceptance rule

Classify the roadmap under plasma physics and nanomaterials. For a quantitative benchmark derived from it, identify the source-supported topic, prediction target, evaluation data, metric and comparator before scoring. Cite the task data and baseline separately when the roadmap excerpt does not supply them. An oncology-specific claim needs evidence connecting its endpoint to the selected plasma research question.

## Exact checks

- `12-10 = 2`
- `(14-10)-(12-10) = 2`
- `(11-10)-(12-10) = -1`

[Publication](https://doi.org/10.1088/0022-3727/44/17/174001)

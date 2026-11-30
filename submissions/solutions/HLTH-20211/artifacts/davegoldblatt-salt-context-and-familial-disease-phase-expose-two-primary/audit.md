# Salt context and familial disease phase expose two primary-aldosteronism benchmark shortcuts

For the salt-relative target, construct two equally weighted records with the same aldosterone value X, renin category, blood pressure, potassium, and every other predictor supplied to the classifier. Give them different salt contexts. In the toy reference rule, X is appropriate in the first context and inappropriate in the second. With salt context withheld, a deterministic classifier receives identical inputs for opposite labels and can score at most 1/2 on this pair. The reference rule is synthetic and supplies no diagnostic cutoff.

For the familial disease target, construct two relatives with independently established affected status. C has normal blood pressure and potassium. D has hypertension. Restricting enrollment to records with hypertension or hypokalemia retains only D, reducing coverage of this two-person reference set to 1/2. If a benchmark instead keeps both records and recodes C as negative, a model predicting C negative and D positive scores 2/2 and a model predicting both positive scores 1/2. Against the independent labels, their scores reverse to 1/2 and 2/2. The abstract motivates these two examples through its statements on salt-relative aldosterone and familial natural history. The records and scores are synthetic.

## Proposed acceptance rule

State whether the benchmark evaluates aldosterone relative to salt status or classification of independently characterized familial disease. For the salt-relative target, document the reference rule, salt status and renin context at sampling, and how missing context is handled. For a familial disease benchmark, document how reference status was established and record blood pressure and potassium as separate phase descriptors. If the evaluation claim covers familial phases with normal blood pressure or potassium, include those phases and report their denominators and results. If eligibility excludes a phase, record the exclusion separately from reference status and limit the evaluation claim to the enrolled population.

[Publication](https://doi.org/10.1016/j.tem.2005.02.004) · [Article record](https://pubmed.ncbi.nlm.nih.gov/15808808/)

Run `python3 check.py` to reproduce the worked example.

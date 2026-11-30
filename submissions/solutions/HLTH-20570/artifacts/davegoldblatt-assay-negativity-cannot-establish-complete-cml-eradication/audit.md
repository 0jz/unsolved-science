# Assay negativity cannot establish complete CML eradication

In a constructed hard-threshold assay model, a baseline burden of 10^12 cells and a detection threshold of one hundred-thousandth of baseline give a threshold of 10^7 cells. Patients with zero and 10^6 residual cells both test negative. A rule labeling every negative result as complete eradication misclassifies the second patient.

For a constructed cohort of 30 patients with complete follow-up through the same prespecified time, assume independent outcomes and a common probability of relapse by that time. With zero relapses, the exact one-sided 95% upper bound solves (1 − p)^30 = 0.05, giving p = 1 − 0.05^(1/30), about 9.5%. This bounds relapse by the specified time in the modeled cohort.

Locator: abstract, the eradication question and the statement about long-term data. All numerical inputs are illustrative. The hard threshold and its mapping to cell count are assumptions.

## Proposed acceptance rule

For an assay endpoint, define the evaluated cohort, report the assay and its detection limit in the reported units, and classify results as detected or undetected. For a relapse endpoint, prespecify the cohort, time origin, and observation window, and report the denominator, relapses, incomplete follow-up, and an uncertainty interval appropriate to the data. Score both endpoints as observations. A claim of complete eradication requires evidence that distinguishes zero residual disease from positive residual disease.

[Publication](https://doi.org/10.1016/j.critrevonc.2011.08.002) · [Article record](https://pubmed.ncbi.nlm.nih.gov/21903413/)

Run `python3 check.py` to reproduce the worked example.

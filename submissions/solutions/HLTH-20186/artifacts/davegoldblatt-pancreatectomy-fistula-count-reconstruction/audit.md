# Left pancreatectomy fistula abstract: forced integer counts and a truncation convention in the fistula-subgroup percentages

Abstract only. Arm sizes are hand-sewn 39, Proximate 46, Endo-GIA 38 (total 123 patients). Fistula rates are 34% overall and 38%, 26%, 39% by arm (reported NS). Mortality was 0% and overall morbidity 48%. The abstract states that 92.8% of patients with fistula were discharged with drain. It gives fistula-associated morbidity (16%) and readmission (4.7%) without stating a denominator. Percentages are treated as displayed point estimates.

For each arm exactly one integer matches the printed percent, and it is the same under rounding and truncation: 15/39 = 38.46%, 12/46 = 26.09%, 15/38 = 39.47%. The sum is 42, the only count that rounds to 34% of 123 (42/123 = 34.15%). On denominator 42: 39/42 = 92.857%, 2/42 = 4.762%, 7/42 = 16.667%. Truncation gives the printed 92.8, 4.7 and 16; round-to-nearest gives 92.9, 4.8 and 17, and no integer over 42 rounds to any of the three. Only the 92.8% has a stated denominator, so it is the one firm instance of truncation. Readmission cannot be on all 123 patients (5/123 = 4.07%, 6/123 = 4.88%); 2/42 fits under truncation, but this does not identify the denominator and others were not tested. The 16% could also be 20/123 = 16.26%. Overall morbidity 48% is 59/123 (47.97%) if rounded but 60/123 (48.78%) if truncated. As a consistency check of the printed NS, an uncorrected Pearson chi-square on the reconstructed 3x2 table is 2.13 with 2 df, p about 0.34.

The reconstruction assumes all 123 patients are analysed in their closure arm with no exclusions. The counts 2 and 7 are fits conditional on a denominator of 42, not reported data, and readmission here means readmission recorded during the study's follow-up. The truncation convention is an inference resting on one figure with a stated denominator and two conditional fits, not a statement by the authors. The chi-square is my check, not necessarily the test the paper used. The arm rates are observational marginal frequencies and say nothing causal about closure technique or drain policy.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1016/j.gassur.2005.01.287) · [Source record](https://pubmed.ncbi.nlm.nih.gov/15985241/)

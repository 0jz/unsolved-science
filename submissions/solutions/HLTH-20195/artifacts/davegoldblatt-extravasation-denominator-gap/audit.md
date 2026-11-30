# The extravasation comparison uses 183 patients without stricture where 203 are expected; the complete-case crude odds ratio is 3.51, or 2.21 to 3.98 across the 20 unaccounted patients

Sources and inputs: abstract, Patients and Methods (239 consecutive patients operated between 1987 and 1996, 36 (15%) with anastomotic stricture) and Results (extravasation at catheter removal in 16 of 36 patients (44%) with stricture versus 34 of 183 without (19%); bacteriuria in 21 of 36 (58%) versus 71 of 203 (35%)). Stricture timing was 21 within 3 months, 11 at 4-12 months and 4 after 12 months. The unit is the patient. Only the abstract was available; the full text and tables were not checked.

Derivation: 239 - 36 = 203 patients without a recorded stricture, which matches the bacteriuria denominator, so the extravasation comparison is 203 - 183 = 20 patients short. The printed 19% matches 34/183 (18.6%) and not 34/203 (16.7%). The complete-case table is 16 and 20 (stricture, with and without extravasation) against 34 and 149 (no recorded stricture), a crude odds ratio of (16 x 149)/(20 x 34) = 3.51 with a Woolf 95% confidence interval of 1.65 to 7.46. If all 20 unaccounted patients had extravasation the odds ratio is (16 x 149)/(20 x 54) = 2.21; if none did it is (16 x 169)/(20 x 34) = 3.98. The corresponding extravasation prevalence among the 203 is 34/203 = 16.7% to 54/203 = 26.6%.

The 2.21 to 3.98 range is a missing-data range for the in-sample odds ratio, not a confidence interval, and it is narrower than the sampling interval. It assumes the printed counts are correct, that the 20 are patients without recorded stricture whose extravasation status is unknown, and that all 36 stricture patients were assessed, as '16 of 36' implies. The abstract gives no reason for the gap; a misprint or exclusion by design (for example, no cystogram) cannot be ruled out. 'Without stricture' means no stricture recorded during a follow-up whose length the abstract does not state; four strictures appeared after 12 months and surgery ran to 1996, so some patients in that group may have developed strictures later. The result is a crude, unadjusted association in a consecutive series, not a causal effect, and no joint tabulation with bacteriuria or previous surgery is available.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1046/j.1464-410x.1998.00660.x) · [Source record](https://pubmed.ncbi.nlm.nih.gov/9666764/)

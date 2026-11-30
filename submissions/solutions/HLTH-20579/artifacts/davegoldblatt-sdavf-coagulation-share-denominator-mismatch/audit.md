# The 27.5% 'coagulation alone' share cannot be a fraction of the 63 technique-describing cohorts that the other percentages use

Sources and inputs: abstract, RESULTS paragraph (no table is in the source extract). The stated unit is the cohort (study): 115 analysed, 63 describing surgical techniques. Displayed shares are single-level laminectomy 52.4%, temporary clipping 11.1% (worded 'of cases'), excision of arterialised veins 15.9% (worded 'of studies'), coagulation alone 27.5% (no unit given), epidural vessel management 11.1% (worded 'of studies').

Treating each one-decimal percentage as a rounded point estimate, I searched for integers k with k/n inside the rounding interval. Over n = 63 the fits are unique: 33 (52.38%), 7 (11.11%), 10 (15.87%) and 7 again. For 27.5% there is no fit over 63 (17/63 = 26.98%, 18/63 = 28.57%) and none over 115 (31/115 = 26.96%, 32/115 = 27.83%). Scanning every denominator from 1 to 63 leaves exactly two fits, 11/40 and 14/51. Extending to 115 adds only 69, 80, 91, 102 and 109. If the base were a subset of the 63 cohorts, coagulation alone would be 11 or 14 cohorts, i.e. 17.5% or 22.2% of the 63, with 23 or 12 cohorts not counted in that base. Separately, the remaining 52 of 115 cohorts (45.2%) are not counted as describing surgical techniques.

The unique fits over 63 show consistency with that denominator, not that 33, 7 and 10 are the reported counts. The pairs 11/40 and 14/51 are arithmetic candidates, not observed counts; the abstract does not say which base was used, and a base counted in another unit (patients, procedures or method mentions), including one larger than 115, is not excluded. The conclusion that 63 is not the base assumes standard rounding to one decimal and no misprint in the 27.5% figure. The reading of temporary clipping as a cohort share rests only on the numerical coincidence with 7/63; a patient-level 11.1% is not ruled out. This is an audit of the review's bookkeeping across cohorts and carries no information about the relative merit of any surgical technique.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1007/s00701-024-06360-z) · [Source record](https://pubmed.ncbi.nlm.nih.gov/39560755/)

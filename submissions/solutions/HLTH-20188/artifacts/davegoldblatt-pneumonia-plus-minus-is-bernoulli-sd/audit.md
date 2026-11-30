# The '+/- 0.43%' attached to the 24.4% pneumonia rate matches a 0/1 standard deviation, not a sampling error for 76/312

Sources and inputs: abstract, RESULTS paragraph only (no table is in the source extract). The denominator is 312 consecutive major pulmonary resections, with pneumonia in 76 patients, printed as '24.4% +/- 0.43%'. Internal checks on the same paragraph hold: 60/76 = 78.9%, 44/76 = 57.9%, and the eleven listed organism counts sum to the stated 56.

P = 76/312 = 0.24359, so p(1-p) = 0.18425 and sqrt(p(1-p)) = 0.4292 (0.4299 with the n-1 form); both display as 0.43. The standard error of the proportion is 0.4292/sqrt(312) = 0.02430, i.e. 2.43 percentage points, which is 5.65 times the printed 0.43. If 0.43 percentage points really were a standard error at this rate, the implied sample size would be 0.18425/0.0043^2, about 9,965, which is about 32 times the stated 312. A Wilson interval with z = 1.96 gives 19.9% to 29.4%.

The abstract does not define the +/- term, so the identification with a 0/1 standard deviation is an inference from a two-digit match, not a statement of what the authors computed; the full text was not available here. The interval assumes the 312 cases are independent patients and uses z = 1.96 as a conventional choice. The result describes the precision of one single-centre retrospective incidence only, and says nothing about the cefazolin susceptibility claim or about any prophylaxis effect.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1016/j.athoracsur.2007.05.059) · [Source record](https://pubmed.ncbi.nlm.nih.gov/17954082/)

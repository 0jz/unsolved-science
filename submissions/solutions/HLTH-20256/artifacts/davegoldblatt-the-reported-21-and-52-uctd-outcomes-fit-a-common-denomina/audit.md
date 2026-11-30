# The reported 21% and 52% UCTD outcomes fit a common denominator of 29 or 33 under nearest-percent rounding

For each integer N from 1 through 41, look for integers e and u such that 20.5 ≤ 100e/N < 21.5 and 51.5 ≤ 100u/N < 52.5. Only N = 29 and N = 33 pass both tests. The corresponding counts for evolution, continued UCTD and improvement or regression are (6, 15, 8) and (7, 17, 9). If the unrepresented patients' evolution status is unknown, the possible totals among all 41 are 6 through 18 in the first reconstruction and 7 through 15 in the second. For example, 14 evolutions among all 41 are compatible with the first reconstruction if 8 of the other 12 evolved. A verifier requiring 21% among all 41 would discard that compatible outcome. Compatibility alone does not establish the true rate.

Under whole-percent truncation, the common denominators are instead 19, 23 and 38. If the percentages use separate denominators, even 41 is possible for the evolution figure under truncation because 9/41 is 21.95%. All counts here are reconstructions. The abstract reports neither the counts nor the disposition of any patients outside a reconstructed denominator.

## Proposed acceptance rule

For a benchmark using these outcomes, require the integer numerator and denominator for each percentage, the reporting convention, and the disposition of the original 41 patients. Score a three-year evolution estimate against an enrolled-cohort target only when the source establishes that target. Until then, report compatibility with explicitly stated reconstructions.

[Publication](https://doi.org/10.1177/039463201002300125) · [Article record](https://pubmed.ncbi.nlm.nih.gov/20378013/)

Run `python3 check.py` to reproduce the worked example.

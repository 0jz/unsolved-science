# The 17.70% pathologic CR in the Albain 2009 row cannot be a proportion of the listed 202 patients

Sources and inputs: Table 1 of the review (authors, treatment, RT, N patients, pathologic CR). Rows used: Albain 2009, CRT, 45 Gy, N = 202, 17.70%; Montemuino 2020, CRT N = 47 with 46.80% and ICT N = 52 with 7.70%; and the seven whole-percent rows (Thomas 2008 CRT 264 with 46% and ICT 260 with 29%, Van Meerbeeck 2007 167 with 5%, Eberhardt 2015 81 with 33%, Pless 2015 CRT 117 with 16% and ICT 115 with 12%, Betticher 2006 90 with 19%). Arm labels are as printed. The unit is patients per arm. The supplied text does not define N (randomized, treated or resected) or the pathologic CR denominator.

Derivation: 17.70% is treated as a displayed one-decimal value, accepting either rounding (17.65 to under 17.75) or truncation (17.70 to under 17.80). With 202 as denominator, 35 patients give 17.33% and 36 give 17.82%, so no integer count fits. Among denominators from 1 to 202, the largest that admits an integer count is 198 (35/198 = 17.68%), the smallest is 45 (8/45 = 17.78%), and more than 20 fit in total (for example 20/113 = 17.70%). Above 202, 36/203 also fits. In contrast, 22/47 = 46.81% and 4/52 = 7.69% are the only counts that fit the Montemuino rows at their listed N. All seven whole-percent rows are compatible with their listed N, but that check has little power when N is near or above 100.

The result is an arithmetic incompatibility between two printed figures. It does not show which is wrong, and it cannot separate a different denominator from a misprint or from a percentage that is not a simple proportion. The bound of 198 holds only if the true denominator is a subset of the listed 202 and the percentage is a simple proportion; it is a ceiling, not an estimate, since denominators as small as 45 fit equally well. If 17.70% is read as a true two-decimal figure, 202 remains incompatible and the ceiling still holds, though 198 itself no longer fits. Compatibility of the Montemuino and whole-percent rows does not prove those percentages were computed on the listed N. The check supports no comparison of treatment effect between rows.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.21037/tlcr-20-472) · [Source record](https://pmc.ncbi.nlm.nih.gov/articles/PMC8107767/)

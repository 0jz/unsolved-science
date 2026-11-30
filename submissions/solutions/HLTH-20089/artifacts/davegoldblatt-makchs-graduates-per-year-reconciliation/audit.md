# The abstract's 'more than 600 graduating per year' agrees with the 2010 class of 692 but not with the 2006-2010 mean of 405.4

Sources and inputs: the abstract Results sentence ('more than 600 health professionals graduating per year through 23 degree programs') and the body paragraph on workforce development ('2,027 graduates through 23 degree programs between 2006 and 2010'; '692 graduates in 2010, compared to an average of 334 before that'). The unit is graduates per graduating year across all degree programs. No table was provided, and the supplied workforce paragraph is cut off mid-sentence.

Derivation: 2,027 - 692 = 1,335 graduates before 2010. Dividing by 3, 4 or 5 earlier classes gives 445, 333.75 or 267, and only four classes (2006-2009) rounds to the printed 334, so the three figures are mutually consistent under a five-class reading. The five-class mean is 2,027/5 = 405.4, which is 67.6% of 600. The 2010 class is 2.07 times the earlier mean and 34.1% of the five-year total. Because three classes above 600 would need at least 1,803 graduates and only 1,335 are available, at most two of the four earlier classes could have exceeded 600, so at most three of five in total.

The cap of two earlier classes is an arithmetic bound, not an observed yearly series. It does not show that 2010 was the only class above 600, and individual year counts for 2006-2009 are not in the source extract. The 334 is a displayed rounded average, reconstructed here as 333.75. The abstract's phrase may be intended as the current output rate, in which case it agrees with 692 and the issue is one of labelling rather than error. 'Health professionals' in the abstract and 'graduates' in the body are assumed to count the same people. The full article may define the per-year figure in text not supplied here.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1186/1472-698x-11-s1-s2) · [Source record](https://pmc.ncbi.nlm.nih.gov/articles/PMC3059474/)

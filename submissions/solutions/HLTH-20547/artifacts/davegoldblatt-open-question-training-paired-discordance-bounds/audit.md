# Transcript-based training study: bounds on unreported paired switching for narrow opening questions

Abstract only (Methods and Results). 27 students each completed two standardized-patient interviews. Narrowly focused questions made up 52%, 74% and 85% of initial, second and third position questions before training, and 11%, 15% and 15% after. Percentages are treated as displayed values rounded to whole percent.

On a denominator of 27 each percentage matches exactly one integer: 14, 20, 23 before and 3, 4, 4 after (for example 14/27 = 51.9%, 23/27 = 85.2%, 4/27 = 14.8%). 27 is the smallest denominator that reproduces all five distinct percentages. For the initial position, c can be at most 3, so (b, c) ranges from (11, 0) to (14, 3); at least 11 of 27 students (41%) switched away from a narrow opening. The largest exact two-sided McNemar p is at (14, 3): 2 x 834/2^17 = 0.0127. For the second position the worst case is (20, 4): 2 x 12951/2^24 = 0.0015. For the third it is (23, 4): 2 x 20854/2^27 = 0.0003. Three times the largest value is 0.038.

This assumes the unit is one question per student per position in both interviews, with all 27 students present at every position. The integer fit supports that, but larger denominators such as 46 or 54 also reproduce the percentages, so it is not proven. The paired tables used are the extreme cases allowed by the marginals, not observed data. The bound concerns only whether the pre/post difference depends on pairing. It does not address the uncontrolled design, differences between the two standardized-patient cases, or the reported question totals (27 to 92 general, 15 to 33 psychosocial), which are not used here.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1016/j.pec.2013.03.022) · [Source record](https://pubmed.ncbi.nlm.nih.gov/23683340/)

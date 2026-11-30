# Electrical burn cohort: the length-of-stay dispersion 7.3 cannot coexist with n = 74, mean 18.6 and range 1-80

Abstract only. 74 electrical injuries among 1399 inpatients (5.3%). Length of hospitalization is 18.6 +/- 7.3 days (range 1-80) and burn size 9.9 +/- 12.9% TBSA (range 1-65). Means and dispersions are treated as displayed values rounded to one decimal.

If one patient stayed 80 days and one stayed 1 day, the sum of squares about the mean is smallest when the other 72 share a common value, here about 18.0 days. At mean 18.6 this gives 61.4^2 + 17.6^2 + 43.8^2/72 = 4106.4, so SD >= 7.45 (divide by 74) or >= 7.50 (divide by 73). Across the rounding interval of the mean (18.55 to 18.65) the smallest lower bound is 7.445, still above the largest value that displays as 7.3 (7.35). If 7.3 were an SEM, the implied SD would be at least 7.25 x sqrt(74) = 62.4, but any 74 values between 1 and 80 with this mean have SD at most sqrt((80-18.65)(18.65-1) x 74/73) = 33.1. The same bounds for TBSA give a feasible SD window of about 6.5 to 22.3, which contains 12.9.

The SD-reading gap is small (about 0.1 day). It depends on exactly 74 patients contributing, on 1 and 80 both being attained, and on the mean being the plain arithmetic mean of those patients. A slightly larger contributing n, or a range taken from a different set of patients, would remove it. The SEM reading fails by a factor of about 1.9 and is robust. The calculation cannot say which printed number is wrong, and cannot test the comparator 26.2 +/- 0.8 because no range is given for it. This is a descriptive-statistics check with no implication for the clinical comparisons.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1111/j.1749-6632.1999.tb07943.x) · [Source record](https://pubmed.ncbi.nlm.nih.gov/10842620/)

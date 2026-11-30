# At 1-in-1000 prevalence, accuracy rewards the never-flag classifier and a 90%/95% screen has PPV 2/113

In a constructed cohort of 100,000 exercisers at the abstract's estimated prevalence, 100 meet the benchmark case definition and 99,900 do not. A flags nobody and has 99.9% accuracy and 50% balanced accuracy. B has assumed sensitivity of 90% and specificity of 95%, yielding 90 true positives, 4,995 false positives and 94,905 true negatives. Its accuracy is 94.995%, its balanced accuracy is 92.5%, and its PPV is 90/5,085 = 2/113, about 1.77%. For a classifier that issues positive flags, PPV is at least one-half when 99,900f ≤ 100s. At s = 0.9 this requires f ≤ 1/1110, or specificity of at least about 99.91%. At s = 1 the limit is 1/999. At another prevalence p, the limit is sp/(1−p). The operating characteristics and cohort counts are constructed.

## Proposed acceptance rule

Prespecify the evaluated population, case-labeling instrument and cutoff. Rank by balanced accuracy and compare with the always-negative baseline. Report sensitivity, specificity and PPV with the prevalence used for PPV. At the illustrative prevalence of 1 in 1,000, report whether the observed false-positive rate meets the threshold s/999 for PPV of at least one-half.

## Exact checks

- `99900*5/100 = 4995`
- `90/(90+4995) = 2/113`
- `(90+94905)/100000 = 18999/20000`
- `99900/100000 = 999/1000`
- `(0+1)/2 = 1/2`
- `(0.9+0.95)/2 = 37/40`
- `90/99900 = 1/1110`

[Publication](https://doi.org/10.34045/sems/2020/39)

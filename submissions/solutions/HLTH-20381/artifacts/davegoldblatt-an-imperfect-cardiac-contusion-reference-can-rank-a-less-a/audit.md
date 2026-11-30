# An imperfect cardiac-contusion reference can rank a less accurate classifier first

Constructed cohort of 200 blunt chest-trauma patients, including 20 with underlying contusion and 180 without. Reference R1 flags 10 of the 20 cases and 18 of the 180 non-cases, giving sensitivity 1/2 and specificity 9/10 against the constructed truth. Classifier A flags exactly the 20 underlying cases. Baseline B flags the 10 cases flagged by R1, two of the ten cases missed by R1, and 16 of the 18 non-cases flagged by R1. B is correct against the constructed truth for 12 cases and 164 non-cases, or 176/200. A is correct for 200/200.

Against R1, A agrees on 10 of 28 reference positives and 162 of 172 reference negatives, for 172/200 agreement. B agrees on 26 of 28 reference positives and 170 of 172 reference negatives, for 196/200 agreement. R1 therefore ranks B first.

Reference R2 flags eight cases and two non-cases, all selected from records both R1 and B flagged. On the same cohort, A agrees with R2 on eight of ten reference positives and 178 of 190 reference negatives, for 186/200. B agrees on ten of ten reference positives and 172 of 190 reference negatives, for 182/200. R2 ranks A first. Apparent prevalence changes from 28/200 to 10/200 while constructed prevalence remains 20/200. The cohort, reference properties and classifier outputs are fictional.

## Proposed acceptance rule

Define the target condition, eligible population, reference construction and any overlap with classifier inputs. Report agreement against the declared reference. For claims about accuracy for underlying contusion, provide an independently adjudicated validation dataset with a stated basis for its labels, or an identifiable model that accounts for plausible dependence among tests and checks sensitivity to its assumptions. Report the validation denominator, selection process and uncertainty. Limit claims from agreement-only evaluations to the declared reference labels.

## Exact checks

- `(10+18)/200 = 7/50`
- `(8+2)/200 = 1/20`
- `20/200 = 1/10`
- `(12+164)/200 = 22/25`
- `(10+162)/200 = 43/50`
- `(26+170)/200 = 49/50`
- `(8+178)/200 = 93/100`
- `(10+172)/200 = 91/100`

[Publication](https://doi.org/10.15360/1813-9779-2008-6-76)

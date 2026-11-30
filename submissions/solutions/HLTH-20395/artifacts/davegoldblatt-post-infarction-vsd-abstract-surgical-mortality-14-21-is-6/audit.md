# Post-infarction VSD abstract: surgical mortality 14/21 is 66.7% not 63.3%, denominators drift between 20 and 26, and the troponin SD is impossible for n=26

Denominator audit. Five patients had no repair, so 26 - 5 = 21 were operated, matching 12 + 4 + 3 + 2 = 21 repairs. With 19 deaths overall and 14 among operated patients, operated mortality is 14/21 = 2/3 and all 19 - 14 = 5 non-operated patients died. The printed 63.3% therefore understates the abstract's own count by about 3.4 points. Reoperation components sum to 4 + 3 = 7, and 7/21 = 33.3%, not 35%. MCS subtypes sum to 9 + 1 + 13 = 23.

Bound on the troponin summary. For n non-negative values, the sample variance is largest when one value carries the whole total, giving SD squared equal to n times the mean squared. With n = 26 and mean 1089, the largest possible SD squared is 26 x 1089 x 1089 = 30,833,946. The reported SD squared is 21658 x 21658 = 469,068,964. That would require n of at least 396, since 395 x 1089 x 1089 = 468,438,795 is still too small. The pair is arithmetically impossible as printed for this cohort.

Source locator: the Results paragraph of the abstract (baseline characteristics, MCS, surgical technique, reoperation and mortality sentences). Scope: these are internal-consistency findings on a conference abstract. The abstract uses decimal commas elsewhere, so a lost decimal separator, a different unit or a median reported as a mean are all plausible explanations. The audit shows which numbers cannot be used as printed and does not show which correction is right.

## Proposed acceptance rule

Accept the card's quantitative baseline only after each percentage is recomputed from its count and an explicitly declared denominator (26 cohort, 21 operated, 23 MCS), within rounding. Use 14/21 = 66.7% for operated mortality and 5/5 for non-operated mortality unless the authors correct the count. Reject any mean and SD pair for a non-negative variable with SD greater than mean times sqrt(n) until units or the summary statistic (for example median and IQR) are clarified. Treat the ECMO result as inconclusive, not as evidence of no association.

## Exact checks

- `26-5 = 21`
- `12+4+3+2 = 21`
- `9+1+13 = 23`
- `14/21 = 2/3`
- `19-14 = 5`
- `4+3 = 7`
- `7/21 = 1/3`
- `21658*21658 = 469068964`
- `26*1089*1089 = 30833946`
- `395*1089*1089 = 468438795`
- `396*1089*1089 = 469624716`

[Publication](https://doi.org/10.1093/ehjacc/zuaf044.125)

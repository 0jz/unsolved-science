# Existing-label agreement can reward a Charcot classifier whose labels fail to distinguish reconstructive tactics

Constructed benchmark of 100 evaluable midfoot cases, split into two existing anatomical types of 50 cases each. Within each type, adjudicators assign each of two abstract tactic options to 25 cases. Classifier A reproduces all 100 anatomical labels. A deterministic tactic prediction based solely on A's label gets 25 cases correct in each type, for 50/100 overall. Classifier B has a separate tactic output. In each type it gets both outputs correct for 35 cases, only the tactic correct for 10, and neither correct for 5. B therefore gets 70/100 old labels and 90/100 reference tactics correct. Old-label agreement ranks A first. Tactic concordance ranks B first. All counts are constructed, and the reversal concerns benchmark rankings.

## Proposed acceptance rule

For submissions claiming midfoot reconstructive decision support, prespecify a held-out midfoot cohort, eligible cases, tactic options, and a reference decision process. For a concordance claim, use adjudicators blinded to model output and a reference that is independently assigned rather than defined by a lookup from the old label. Compare systems on the same cases and report the evaluable denominator. Report old-label agreement separately. Any claim of improved patient outcomes requires a design that can compare the consequences of the alternative tactics.

## Exact checks

- `(25+25)/(50+50) = 1/2`
- `(35+35)/(50+50) = 7/10`
- `(35+10+35+10)/(50+50) = 9/10`
- `100/100-70/100 = 3/10`
- `90/100-50/100 = 2/5`

[Publication](https://doi.org/10.14341/dm13118)

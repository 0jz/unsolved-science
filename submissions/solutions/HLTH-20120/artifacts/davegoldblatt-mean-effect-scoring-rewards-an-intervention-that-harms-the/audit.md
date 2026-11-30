# Mean-effect scoring rewards an intervention that harms the underrepresented group, and sample makeup inflates its lead

In a constructed fixed benchmark, group A makes up 4/5 of the target population and B makes up 1/5. At the same fixed horizon, their baseline mean healthy-life-years are 10 and 8, a gap of 2. X changes the means by +2 and −1, producing levels of 12 and 7, a gap of 5, and a target-weighted improvement of 7/5. Y changes the means by +1 and +2, producing levels of 11 and 10, a gap of 1, and a target-weighted improvement of 6/5. Mean-only scoring puts X ahead by 1/5. Under the proposed rules X fails the subgroup floor and gap checks, and Y passes all three checks. In a benchmark sample with 19/20 A and 1/20 B, the raw mean improvements are 37/20 for X and 21/20 for Y. X's apparent lead rises to 4/5. Target weighting restores the lead to 1/5 before the equity checks are applied. All values are constructed subgroup means.

## Proposed acceptance rule

Prespecify the target population, mutually exclusive and exhaustive subgroup definitions, target weights, outcome horizon, and baseline mean for each subgroup. Score improvement by the target-weighted mean of within-subgroup changes from the common baseline. Require a positive score and require each subgroup change to meet a prespecified floor, set to zero in this example. Compute the best-to-worst subgroup gap from outcome levels before and after the intervention. Require the gap to stay the same or narrow. Publish the subgroup means and checks used to determine acceptance.

## Exact checks

- `4/5*2+1/5*(-1) = 7/5`
- `4/5*1+1/5*2 = 6/5`
- `19/20*2+1/20*(-1) = 37/20`
- `19/20*1+1/20*2 = 21/20`
- `7/5-6/5 = 1/5`
- `37/20-21/20 = 4/5`
- `10-8 = 2`
- `12-7 = 5`
- `11-10 = 1`

[Publication](https://doi.org/10.3389/fpubh.2025.1657102)

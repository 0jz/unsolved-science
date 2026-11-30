# A late-tissue dose comparison can reverse the nominal dose ranking, and salvage-cohort survival rankings depend on the time origin

For illustration, suppose a tumor point and a specified normal-tissue point each receive the full modeled dose in each course. Use the linear-quadratic biologically effective dose D × (1 + d/k), with total dose D, dose per fraction d and assumed tissue parameter k. Compare X, 60 Gy in 30 fractions, with Y, 40 Gy in 5 fractions. At k = 10 Gy, both give 72 Gy of modeled tumor BED. At k = 3 Gy, the late-tissue BED is 100 Gy for X and 440/3 Gy for Y. The literal claim that Y gives no greater late-tissue BED than X would pass a nominal-dose check (40 ≤ 60) and fail the specified tissue calculation (440/3 > 100). The excess is 7/15, about 46.7%. These are hypothetical point exposures for a single course, with no measured organ dose or cumulative re-irradiation outcome.

For the survival counterexample, suppose patients in cohort A recur 6 months after surgery and die at month 18, while patients in B recur at month 24 and die at month 30. Stipulate that each patient's dates would be identical under either treatment strategy. B ranks higher from surgery, 30 versus 18 months. A ranks higher from recurrence, 12 versus 6 months. The surgery-origin score therefore gives the wrong ranking for the literal question of survival after recurrence, even with zero treatment effect by construction. All dates are hypothetical.

## Proposed acceptance rule

For a modeled dose endpoint, specify the tissue and dose location or volume, its exposure per fraction, and the conversion assumptions. For a cumulative re-irradiation endpoint, also specify the prior exposure at the corresponding location and how the courses are combined. For survival, define cohort eligibility, recurrence site and a common time origin appropriate to the question. A comparison intended to estimate treatment effect must also address how patients entered each treatment group.

## Exact checks

- `60*(1+2/10) = 72`
- `40*(1+8/10) = 72`
- `60*(1+2/3) = 100`
- `40*(1+8/3) = 440/3`
- `18-6 = 12`
- `30-24 = 6`

[Publication](https://doi.org/10.62177/apjcmr.v2i5.1752)

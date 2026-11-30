# An event-free ECG-screened cohort can occur with or without a reduction in sudden cardiac death

Constructed examples under a Poisson event-count model. The abstract provides none of the incidence figures. Take a no-ECG rate of 2 per 100,000 athlete-years and observe 50,000 ECG-group athlete-years. If ECG leaves the rate unchanged, the expected count is 1 and the probability of zero deaths is exp(-1), about 36.8%. If ECG halves the rate, the expected count is 0.5 and the probability of zero is exp(-0.5), about 60.7%. Zero favors the latter of these two specified models while remaining common under both.

With zero events over N athlete-years, the exact one-sided 95% Poisson upper rate bound is -ln(0.05)/N, approximately 3/N. An upper bound at or below 1 per 100,000 requires 299,574 whole athlete-years, or about 300,000. That calculation bounds the ECG-group rate alone. For example, if the ECG group has zero deaths in 300,000 athlete-years and an independent no-ECG group has one in 50,000, the no-ECG point estimate is 2 per 100,000. Under equal rates and conditional on the one observed death, its probability of occurring in the no-ECG group is 50,000/350,000 = 1/7, about 14.3%. The one-sided exact comparison therefore fails to establish a lower ECG-group rate at the 5% level.

## Proposed acceptance rule

For a catalog claim of a lower sudden cardiac death rate, prespecify the athlete eligibility and age band, the event definition, follow-up and exposure rules, and the ECG-inclusive and no-ECG comparison groups. Report events and athlete-years for both groups. Prespecify an acceptable rate-ratio limit at or below 1 and require a one-sided 95% upper confidence bound for the rate ratio to fall below it, using a method that incorporates uncertainty in both groups. A claim that ECG caused the reduction also requires a design and analysis that justify the causal comparison. State the event-count model whenever using a zero-event bound.

[Publication](https://doi.org/10.4172/2155-9880.1000e117)

Run `python3 check.py` to reproduce the worked example.

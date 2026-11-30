# Identical observational data can imply different exercise effects on arrhythmic event risk in Brugada syndrome

Consider a hypothetical cohort of people with Brugada syndrome. E=1 denotes exercise during a specified interval and E=0 denotes rest over the same interval. Y=1 denotes an arrhythmic event during a fixed subsequent observation window. Each observed risk uses all people in the corresponding exposure group as its denominator. Each intervention risk uses the same target cohort under the specified exposure. Let V=1 denote high vagal tone. The observed data contain one V value per person without timing information.

In Model A, draw E with P(E=1)=1/2, then draw V before the outcome window with P(V=1|E=1)=3/5 and P(V=1|E=0)=1/5. Draw Y from V alone, with event probabilities 1/50 at V=1 and 1/100 at V=0. The observed and intervention risks are both 2/125 under exercise and 3/250 under rest. The observed and causal risk ratios are both 4/3.

In Model B, draw baseline V first with P(V=1)=2/5, then draw E with P(E=1|V=1)=3/4 and P(E=1|V=0)=1/3. Draw Y using the same probabilities conditional on V. This reproduces the full observed joint distribution of E, V, and Y. Setting E leaves baseline V unchanged, so both intervention risks are 7/500 and the causal risk ratio is 1.

All probabilities are illustrative. The counterexample concerns the causal effect on risk in the specified subsequent window. It provides no estimate of event incidence during exercise.

## Proposed acceptance rule

For a causal effect claim, specify the Brugada syndrome population, exercise and comparison conditions, outcome window, and timing of vagal-tone measurement. Require a design or explicit identification assumptions that justify estimating the intervention contrast, such as randomized assignment with complete adherence and outcome ascertainment, or sufficient pre-exposure confounder adjustment with consistency and positivity. A baseline measurement can establish temporal order for that measurement. Baseline timing and within-person change alone each leave causal identification unresolved. Score estimates as associations when the causal contrast remains unidentified.

## Exact checks

- `1/2*3/5+1/2*1/5 = 2/5`
- `2/5*3/4 = 1/2*3/5`
- `3/5*1/3 = 1/2*2/5`
- `2/5*1/4 = 1/2*1/5`
- `3/5*2/3 = 1/2*4/5`
- `3/5*1/50+2/5*1/100 = 2/125`
- `1/5*1/50+4/5*1/100 = 3/250`
- `(2/125)/(3/250) = 4/3`
- `2/5*1/50+3/5*1/100 = 7/500`
- `(7/500)/(7/500) = 1`

[Publication](https://doi.org/10.1055/s-0043-107240)

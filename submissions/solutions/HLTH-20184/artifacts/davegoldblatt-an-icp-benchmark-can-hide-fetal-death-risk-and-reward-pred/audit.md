# An ICP benchmark can hide fetal-death risk and reward prediction of marker-triggered preterm delivery

Constructed example. Of 1,200 ICP pregnancies, 400 are marker-positive and 800 are marker-negative. All positives undergo marker-triggered delivery before term. Observed fetal deaths are 0/400 among positives and 2/800 among negatives. Without marker-triggered delivery, World A has 12/400 fetal deaths among positives and 2/800 among negatives, or 3% versus 0.25%. World B has 1/400 and 2/800, both 0.25%. Assume the intervention averts all positive-group deaths in each world and that negative-group outcomes are unchanged. The observed fetal-death table and the 400 marker-triggered preterm deliveries are identical. In this construction, observing positive pregnancies under the policy without marker-triggered delivery would distinguish the worlds.

In a separate constructed cohort of 1,000 pregnancies with 5 fetal deaths, an always-negative classifier gets 995 classifications right and detects 0/5 deaths. A classifier with 4/5 sensitivity and 950/995 specificity gets 954 classifications right. Raw accuracy favors the always-negative classifier. All counts and intervention effects are illustrative. The abstract supplies the outcomes and monitoring question.

## Proposed acceptance rule

State the outcome, eligible ICP pregnancy denominator, follow-up, and management policy for each prediction target. A claim about fetal-death risk under a policy without marker-triggered delivery requires data from that policy or an explicit identification argument. Use a randomized test-and-treat comparison to evaluate the assigned strategies. Report spontaneous and clinician-initiated preterm delivery separately, and keep clinician-initiated deliveries out of scores for spontaneous prematurity. For each target, report sensitivity and specificity at a prespecified operating point and give the event count and denominator.

## Exact checks

- `12/400 = 3/100`
- `1/400 = 2/800`
- `995/1000 = 199/200`
- `(4+950)/1000 = 954/1000`

[Publication](https://doi.org/10.3748/wjg.14.5781) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC2751886/)

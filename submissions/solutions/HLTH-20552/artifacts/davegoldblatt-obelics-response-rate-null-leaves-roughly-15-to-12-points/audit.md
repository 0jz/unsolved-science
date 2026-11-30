# OBELICS response-rate null leaves roughly -15 to +12 points unexcluded and cannot distinguish 'timing irrelevant' from 'window open in only some patients'

Source locator: the opening paragraph reporting response rates of 56.5% (sequential) and 57.4% (concomitant) with odds ratio 0.96 and interval 0.55 to 1.68. Consistency check: (565/435)/(574/426) = 8023/8323, about 0.964, matching the reported 0.96. Converting the interval: control odds are 574/426. Multiplying by 1.68 gives a rate of 4018/5793, about 69.4%. Multiplying by 0.55 gives 3157/7417, about 42.6%. The compatible absolute differences therefore run from about -14.8 to +12.0 points. The log-scale interval width implies a standard error near 0.285, which for two equal arms at about 57% response corresponds to roughly 100 patients per arm. This is an approximation that assumes an unadjusted Wald interval.

Two constructed worlds give the same observed rate. World A: schedule timing does not change any patient's response probability, and the experimental rate is about 56.5% by chance variation around 57.4%. World B: half of patients have an open window at day 4 and respond at 68.5%, while half are outside it and respond at 44.5%. The average is (68.5 + 44.5)/2 = 56.5%. World B contains a real and sizeable timing effect in both directions, yet is indistinguishable from A at arm level.

Scope limit: the absolute-scale bounds are derived from the summary figures quoted in the commentary, not from patient-level data, and a stratified or adjusted analysis would shift them slightly. The mixture inputs are constructed and say nothing about the true proportion of patients in window at 4 days.

## Proposed acceptance rule

Classify the sequencing result as 'inconclusive within about -15 to +12 response-rate points', not as refuting or confirming a normalisation-window effect. Accept a claim about schedule timing only if (a) a per-patient window-status measure is recorded before chemotherapy (the imaging approach the commentary proposes would qualify), (b) the test is the prespecified interaction between window status and arm, and (c) a margin on the absolute response-rate difference is declared in advance. Explanations of the null that predict the same arm-level rate as the no-effect model receive no evidential credit.

## Exact checks

- `(565*426)/(435*574) = 8023/8323`
- `(168*574)/(168*574+100*426) = 4018/5793`
- `(55*574)/(55*574+100*426) = 3157/7417`
- `(685+445)/2 = 565`

[Publication](https://doi.org/10.3389/fonc.2021.751986) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC8497981/)

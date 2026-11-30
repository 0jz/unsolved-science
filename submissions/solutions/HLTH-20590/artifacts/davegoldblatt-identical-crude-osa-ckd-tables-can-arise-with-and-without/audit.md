# Identical crude OSA–CKD tables can arise with and without a causal effect

Constructed Population A has 1,000 obese and 1,000 non-obese people. OSA has no causal effect by construction. Each person's hypothetical CKD outcome is the same with or without OSA, and OSA assignment is independent of that outcome within each obesity stratum. In the obese stratum, 600 people have OSA and 400 do not. CKD risk is 20% in both groups, yielding 120 and 80 expected cases. In the non-obese stratum, 200 people have OSA and 800 do not. CKD risk is 5% in both groups, yielding 10 and 40 expected cases. The within-stratum risk ratio is 1 in both strata. The crude risks are 130/800 = 13/80 with OSA and 120/1200 = 1/10 without OSA, giving a risk ratio of 13/8.

Constructed Population B has the same stratum sizes. Each stratum has 400 people with OSA and 600 without. Within each stratum, OSA assignment is independent of the hypothetical CKD outcomes, and the model assigns CKD risks of 13/80 under OSA and 1/10 without OSA. These assumptions give a causal risk ratio of 13/8 in each stratum and yield 65 and 60 expected cases per stratum, respectively. The two populations thus have the same expected crude table, with 130 cases and 670 noncases among people with OSA and 120 cases and 1,080 noncases among people without OSA. Both pass a rule that treats a crude risk ratio above 1.5 as evidence of an independent effect, although A has zero effect by construction. The stratum-specific ratios distinguish these two models under the stated assumptions. The abstract supplies the motivation about shared risks and a possible independent effect. All counts and risks are synthetic, and the example supplies no empirical estimate or resolution of reverse causation.

## Proposed acceptance rule

For a causal submission, prespecify the target population, OSA exposure definition, kidney outcome, follow-up interval, and causal estimand. Document the temporal order and justify the identification assumptions and adjustment set using the proposed causal relationships. Address age, obesity, hypertension, and diabetes as source-named factors, with adjustment determined by each factor's timing and role for the selected estimand. Report the crude association alongside the stratum-specific or adjusted estimate and state the assumptions needed for a causal interpretation. A crude-only result can support a co-occurrence claim. Require a separate identification argument before it passes screening as evidence of an independent effect.

## Exact checks

- `120/600 = 80/400`
- `10/200 = 40/800`
- `(120+10)/(600+200) = 13/80`
- `(80+40)/(400+800) = 1/10`
- `(13/80)/(1/10) = 13/8`
- `400*13/80 = 65`
- `600*1/10 = 60`
- `65+65 = 120+10`
- `60+60 = 80+40`

[Publication](https://doi.org/10.21037/jtd.2017.12.12) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC5863105/)

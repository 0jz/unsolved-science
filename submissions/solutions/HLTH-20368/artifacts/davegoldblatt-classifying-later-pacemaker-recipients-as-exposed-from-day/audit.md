# Classifying later pacemaker recipients as exposed from day zero can reverse a TAVR mortality contrast

Constructed cohort of 1,000 TAVR recipients with complete mortality follow-up. By day 30, 200 have received PPI and are alive, 30 have died without PPI, and 770 are alive without PPI. Between day 30 and one year, 20 PPI recipients and 77 no-PPI survivors die. The day-zero comparison using future PPI status gives 20/200 versus 107/800, an apparent PPI advantage of 27/800, or 3.375 percentage points. The landmark comparison gives 20/200 versus 77/770, both 10%.

In a second constructed cohort, change only the number of PPI deaths after day 30 from 20 to 21. In that cohort, the day-zero comparison gives a 2.875-percentage-point apparent PPI advantage, while the landmark comparison gives 10.5% versus 10%, a 0.5-percentage-point PPI disadvantage. Each comparison uses the same underlying records within its cohort. These examples establish what the timing rule can do to the contrast. Whether it accounts for any published result remains untested.

## Proposed acceptance rule

Require the analysis to declare the time origin, exposure definition, eligible population, denominator, and estimand. For follow-up beginning at valve replacement, count patients as unexposed until actual implantation. For a day-30 landmark, define exposure by implantation through day 30 and start follow-up among patients alive at that landmark. Identify the procedure population and state the confounding assumptions behind any causal interpretation, including how pre-procedure conduction disease is handled if relevant. If a simulation uses a PPI proportion, identify its population and source or label it as a scenario assumption.

## Exact checks

- `1000-200-30 = 770`
- `30+77 = 107`
- `107/800-20/200 = 27/800`
- `20/200 = 1/10`
- `77/770 = 1/10`
- `107/800-21/200 = 23/800`
- `21/200-77/770 = 1/200`

[Publication](https://doi.org/10.1111/jocs.16936) · [Article record](https://pubmed.ncbi.nlm.nih.gov/36131526/)

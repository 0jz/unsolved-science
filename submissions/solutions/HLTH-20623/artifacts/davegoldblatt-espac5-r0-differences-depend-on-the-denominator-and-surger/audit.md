# ESPAC5 R0 differences depend on the denominator, and surgery-origin DFS requires its own analysis-set definition

The underlying trial randomised 33 patients to immediate surgery and 20, 20 and 17 to the three neoadjuvant groups. After exclusions, the corresponding counts were 31, 19, 20 and 16. Of the 86 analysed patients, 51 had a resection. The R0 difference among those resected is 7/30 − 3/21 = 19/210, or 9.05 percentage points. Across the analysed groups it is 7/55 − 3/31 = 52/1705, or 3.05 points. For the reported DFS hazard ratio of 0.53 and 95% interval 0.28–0.98, the log-interval width divided by 3.92 is about 0.320. Dividing |ln(0.53)| by that value gives z ≈ 1.99 and a two-sided normal p ≈ 0.047. The reported 0.016 would require methodological information beyond the abstract to reconcile with this calculation.

Constructed clock comparison, with complete follow-up. Define an event as progression, recurrence or death. Each arm has ten patients. In the immediate-surgery arm all undergo resection at month 0, four have an event at month 2, and six remain event-free through month 20. In delayed-surgery world B, four have an event at month 2 and miss surgery. The other six undergo resection at month 3 and remain event-free through month 20. In delayed-surgery world A, all ten remain event-free through month 20, but four miss surgery for unrelated reasons and the same six undergo resection at month 3. In both worlds the delayed arm has 6/10 resected and 6/6 event-free one year after surgery, versus 10/10 and 6/10 in the immediate arm. Yet the delayed arm's one-year event-free proportion from randomisation is 6/10 in B and 10/10 in A. A benchmark that interprets the identical surgical-clock improvement as an improvement for all patients would give the wrong answer in B. The example defines its own surgical analysis set and makes no assumption about the trial's exact DFS set.

## Proposed acceptance rule

Match each benchmark claim to its population, outcome and time origin. For R0 achievement among analysed patients, count an analysed patient without resection as having no R0 resection and use 3/31 versus 7/55. For R0 among resected patients, use 3/21 versus 7/30. A claim covering all 90 randomised patients must address the four exclusions explicitly. A surgery-origin DFS comparison must specify eligibility for that analysis and handling of censoring. For a claim about all patients from randomisation, define an outcome observable on that clock, including for patients who never undergo surgery. Before requiring numerical agreement between a hazard-ratio interval and a p-value, establish which methods generated them.

## Exact checks

- `33+20+20+17 = 90`
- `31+19+20+16 = 86`
- `19+20+16 = 55`
- `21+30 = 51`
- `68-51 = 17`
- `7/30-3/21 = 19/210`
- `7/55-3/31 = 52/1705`
- `6/6-6/10 = 2/5`
- `6/10-6/10 = 0`
- `10/10-6/10 = 2/5`

[Publication](https://doi.org/10.1016/s2468-1253(22)00393-4) · [Article record](https://pubmed.ncbi.nlm.nih.gov/36521503/) · [Article record](https://pubmed.ncbi.nlm.nih.gov/36521500/)

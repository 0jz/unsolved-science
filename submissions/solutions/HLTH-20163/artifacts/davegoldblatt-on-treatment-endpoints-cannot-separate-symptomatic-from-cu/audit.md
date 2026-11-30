# On-treatment endpoints cannot separate symptomatic from curative effect

Constructed illustration, not source data. Use a functional index where 100 is healthy and the untreated diseased state is 50. Candidate S, purely symptomatic, reads 95 during treatment and 50 after treatment stops. Candidate C, restorative, reads 90 during treatment and 90 after it stops. An on-treatment leaderboard gives S a gain of 95 - 50 = 45 and C a gain of 90 - 50 = 40, so S beats C. An off-treatment readout gives S a gain of 50 - 50 = 0 and C a gain of 90 - 50 = 40, and the ranking flips. If S also read 90 on treatment, the two would be exactly tied on the on-treatment score while differing by 40 points on the durable one.

The pair shows that the measurement time, not the size of the score, carries the information about the paper's named contrast. A benchmark lacking a post-treatment readout cannot verify progress on the curative half of the third aim, however reproducible it is.

Source locator: the three-part statement of the challenge in the introduction and the summary paragraph contrasting palliative and curative drug development, plus the passage separating cases with and without sufficient remaining viable tissue. Scope limit: the numbers are invented to show a scoring reversal. They do not describe any real therapy, and the argument concerns benchmark specification, not clinical practice.

## Proposed acceptance rule

Accept a result as evidence toward the curative aim only if the scored endpoint is defined at a pre-declared time after exposure has ended, and is reported next to the on-treatment value. Because the paper's second aim concerns localized delivery systems, including implanted ones, the end of exposure is counted from the modelled clearance, exhaustion or removal of the agent and its carrier, not from the last administration, and the washout basis is stated. A durable post-exposure readout is necessary for a curative claim but does not by itself establish one. Results with on-treatment endpoints only are classified as unresolved between symptomatic and curative, and do not count toward the curative aim. Following the paper's own boundary condition, results must also state the amount of viable tissue assumed at baseline, and claims must not be extended across that boundary.

## Exact checks

- `95-50 = 45`
- `90-50 = 40`
- `50-50 = 0`

[Publication](https://doi.org/10.3389/fphar.2011.00005) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC3108500/)

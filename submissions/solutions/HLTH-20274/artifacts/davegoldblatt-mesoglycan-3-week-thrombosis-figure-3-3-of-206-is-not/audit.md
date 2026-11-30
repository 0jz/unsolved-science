# Mesoglycan 3-week thrombosis figure (3.3% of 206) is not a rounded k/206, and its p<0.005 tier depends on the unnamed test

Source locator: the paragraph on mesoglycan, where a multicentre study with 192 control and 206 treated patients is summarised with thrombosis rates at 1 and 3 weeks. Reconstruction of the four cells: 0.125*192 = 24 exactly. 13/206 = 6.31%. 20/192 = 10.42%. For the 3-week mesoglycan cell, 6/206 = 2.91% and 7/206 = 3.40%, so no integer gives 3.3% when rounded to one decimal. Truncating to one decimal gives 3.3% for 7/206 and leaves the other three percentages unchanged, so a single truncation rule regenerates all four figures with 7 events.

Taking 7 events, the 2x2 table is 20/172 versus 7/199. Pearson chi-square = 398*(20*199 - 172*7)^2 / (192*206*27*371) = 23961391/3095253, about 7.741, corresponding to a two-sided p of about 0.0054. The 1-df critical value for 0.005 is about 7.879, so the stated tier is missed by the two-sided Pearson test. The continuity-corrected statistic is about 6.67 (p about 0.01), so it does not rescue it. The likelihood-ratio chi-square for the same table is about 8.00 (p about 0.0047), and a one-sided Pearson test gives about 0.0027, so both of those meet the tier. Taking 6 events gives a Pearson chi-square of about 9.16 (p about 0.0025), which meets the tier but corresponds to 2.9%. The week-1 comparison (24/192 vs 13/206) gives a chi-square of about 4.51, p about 0.03, consistent with the stated p<0.05.

Scope limit: the counts are reconstructed from the commentary's rounded percentages, not taken from the underlying study, which may have used follow-up denominators smaller than the enrolled groups, a truncating rounding rule, or a different test. The finding is that the summary as transcribed cannot be regenerated under round-to-nearest with a two-sided Pearson test, not that the underlying effect is absent. Under either reconstruction the 3-week difference is below 0.01 by the uncorrected Pearson test.

## Proposed acceptance rule

Accept a thrombosis-rate baseline for this card only as integer events over an explicit per-timepoint denominator (k/n at week 1 and week 3, with attrition stated), together with the named test, its sidedness and the rounding rule. Reject any entry whose percentage cannot be regenerated from k/n under the declared rounding rule. Treat the 3-week significance tier as test-dependent until the original counts and test are checked. With k=7 it holds under a likelihood-ratio or one-sided test and fails under two-sided Pearson and continuity-corrected tests. With k=6 it holds under Pearson, but the percentage becomes 2.9%. Record the 7-day nifedipine comparison as reported with the bound p<0.054, which does not establish significance at 0.05.

## Exact checks

- `192*125/1000 = 24`
- `7*10000-206*335 = 990`
- `206*325-6*10000 = 6950`
- `20*199-172*7 = 2776`
- `398*2776*2776/(192*206*27*371) = 23961391/3095253`

[Publication](https://doi.org/10.1007/s10151-023-02889-w) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC10710963/)

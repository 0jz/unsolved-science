# Printed category percentages do not close on 650 respondents, and the positive theme counts exceed their stated total by one

Sources and inputs: abstract only; no full-text tables were available. Participant level: 650 respondents from 29 countries answered open questions in an online survey; 14.3% were categorised as purely positive, 27.9% as mixed and 57.7% as only negative, described as shares 'of the total participants'. Statement level: 749 negative, 180 positive and 53 mixed statements; positive themes 14 (symptom reduction), 14 (sleep) and 153 unspecified; negative themes 316, 169, 62, 11 and 191 unspecified; one mixed theme with 28.

A count k prints as p% to one decimal when 1000k/N lies in [10p - 0.5, 10p + 0.5). For N = 650 this gives 93 for 14.3% and 375 for 57.7%, and no integer for 27.9% (the window is 181.03 to 181.68). The residual 650 - 93 - 375 = 182 is exactly 28.0%. Truncation does not rescue 27.9% either (181/650 = 27.85%, 182/650 = 28.00%). Searching every N from 1 to 650 for three integer counts that sum to N and reproduce all three printed values, the largest solution is N = 594 with 85/166/343 (14.31%, 27.95%, 57.74%). Under the assumptions below, at least 56 of the 650 would lie outside the categorised denominator. Statement level: 316 + 169 + 62 + 11 + 191 = 749; 14 + 14 + 153 = 181, one more than 180. Unspecified statements are 153/180 = 85.0% of positive and 191/749 = 25.5% of negative statements; 53 - 28 = 25 mixed statements are outside the one mixed theme.

The bound N <= 594 assumes the three categories are mutually exclusive and exhaustive of one denominator, and that all three percentages are correct half-up roundings. N = 594 is an upper bound and a witness, not an observed count; smaller denominators may also fit. A 0.1-point slip in one printed percentage on N = 650 explains the figures equally well, and the abstract cannot separate these explanations. The 93 and 375 are conditional on N = 650 and are not reported counts. The abstract does not link statements to participants, so no person-level theme prevalence follows. The 181 vs 180 gap could reflect one statement coded to two themes or a misprint.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1093/schbul/sbaa002) · [Source record](https://pmc.ncbi.nlm.nih.gov/articles/PMC7345822/)

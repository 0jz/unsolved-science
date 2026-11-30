# If all three percentages share the 135-respondent denominator, at least 78 nephrologists endorsed all three leading pruritus treatments

Sources and inputs: abstract, Results. 135 nephrologists participated, and 'the main treatment used is antihistamines (96%), followed by moisturizers/anaesthetics (93%) and modification of the dialysis regimen (70%)'. The unit is the respondent. The abstract does not give the item wording, the response format or item-level denominators; only the abstract was available.

The three percentages sum to 259%, so respondents could endorse more than one option. If each percentage is of all 135, the integer counts that round to the printed values are 129 or 130 (96%), 125 or 126 (93%) and 94 or 95 (70%). The inclusion-exclusion lower bound is A + B - N for two sets and A + B + C - 2N for three. With the smallest admissible counts, the antihistamine-and-moisturizer overlap is at least 129 + 125 - 135 = 119 (88.1%) and the three-way overlap is at least 129 + 125 + 94 - 270 = 78 (57.8%). The three-way overlap cannot exceed the dialysis-modification count, so it is at most 95 (70.4%), and at most 135 - 129 = 6 respondents did not endorse antihistamines. On the printed point values the three-way bound is 96 + 93 + 70 - 200 = 59%; allowing each printed value to be up to 0.5 points too high, it is 57.5% for any denominator shared by the three items.

These are logical bounds, not observed cross-tabulations; the true three-way count may be anywhere from 78 to 95. The counts assume every percentage is of all 135 respondents, and the percentage bound assumes one shared denominator; item non-response that differs between treatments would break both. Endorsing three options means a respondent reports using each somewhere in their practice. It does not show that any patient receives them together, how often each is used, or that any option is effective. The respondents are survey participants, most engaged in haemodialysis, and the abstract gives no response rate, so the result does not generalise beyond them.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1016/j.nefroe.2023.03.012) · [Source record](https://pubmed.ncbi.nlm.nih.gov/37069038/)

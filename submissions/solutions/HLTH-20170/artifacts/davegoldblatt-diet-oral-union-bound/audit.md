# At least 32.7% of 'Diet AND oral health' PubMed hits lie outside all seven diet-oral-systemic searches, if the searches nest

Inputs are from Table 1 (row 'Diet AND oral health': 9,998 all years, 8,488 for 2000-2022) and Table 3 (seven 'Diet AND X AND oral health' rows: 959, 1,216, 2,421, 357, 207, 71 and 1,497 all years; 862, 1,059, 2,145, 306, 196, 68 and 1,394 for 2000-2022). Table 1 'Diet AND X' and Table 2 'Oral health AND X' counts are used only as nesting checks. Table 2 lists Alzheimer's disease before pregnancy outcomes while Table 3 lists them in the opposite order, so rows were matched by label. The unit is a PubMed record count per search string.

If each three-term result set is a subset of 'Diet AND oral health', the union of the seven sets is at least the largest set and at most the sum. All years: sum = 6,728 and max = 2,421, so records retrieved by none of the seven number between 9,998 - 6,728 = 3,270 (32.7%) and 9,998 - 2,421 = 7,577 (75.8%). The floor is below one third, since 3 x 3,270 = 9,810 is less than 9,998. For 2000-2022: sum = 6,030 and max = 2,145, giving 2,458 to 6,343 of 8,488 (29.0% to 74.7%). Differencing the columns gives an earlier remainder of 1,510 parent records, 698 summed three-term hits and a largest row of 276, giving 812 to 1,234 (53.8% to 81.7%). Every three-term count is below both of its two-term parents, and the printed Table 3 percentages reproduce from the counts.

These are bounds, not observations. The seven sets overlap to an unreported degree, so the true uncovered count sits somewhere inside each interval. The two period intervals overlap (53.8% is below 74.7%), so the tables do not show whether the uncovered share was higher or lower before 2000; the difference in floors only reflects how small the summed counts are relative to the parent. The subset assumption requires strict Boolean AND with the same term expansion and the same search date for all rows; the exact query strings and the asterisk footnote on '2000 to 2022' are not in the cited text. The 'earlier remainder' is a column difference and would include any records without a usable date. 'Retrieved by none of the seven' describes matching on these search phrases, not the subject matter of the papers.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.3389/froh.2022.999817) · [Source record](https://pmc.ncbi.nlm.nih.gov/articles/PMC9448949/)

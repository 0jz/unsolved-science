# Basal insulin Delphi: the IPRAS-IPR column is reproduced in all 29 rows by 3.75 x |centre - 5| minus the percentile spread, with no base term

Sources and inputs: Table 1 (Results of Delphi process; the source extract repeats it as a second parsed table), columns 30th percentile, 70th percentile and IPRAS-IPR for statements 1 to 29. Ratings are on a 9-point scale from a panel described as 31 diabetologists, and the abstract says the RAND/UCLA Appropriateness Method was adopted to assess disagreement. All 29 rows print Agreement = Yes, with 26 Relevant, 2 Uncertain and 1 Irrelevant.

Four rows have zero spread: statements 1, 8 and 24 (9,9 giving 15.00) and statement 3 (8,8 giving 11.25). If the column is slope x |centre - 5| + base - spread, these give slope = 15.00 - 11.25 = 3.75 and base = 4 x 11.25 - 3 x 15.00 = 0; allowing 0.005 rounding on each printed value, slope lies in 3.74 to 3.76 and base in -0.035 to +0.035. The unit coefficient on spread is checked by rows sharing centre 8: spreads 0, 1.4 and 2 (statements 3, 22 and 28) print 11.25, 9.85 and 9.25. Applying 3.75 x |centre - 5| - spread to all 29 rows reproduces every printed value to within the 0.005 rounding half-width, including the only row centred below 5 (statement 4: 1 and 4.7 give 4.3625, printed 4.36) and the fractional-percentile rows (7.3 and 9 give 10.1125, printed 10.11). The smallest margin is statement 13 at 1.75, then statement 15 at 2.63.

The functional form is a fit to the printed table, not a formula quoted from the paper, and the slope and base intervals are conditional on that form. The RAND/UCLA manual provides the comparison constants 2.35 and 1.5. Under them no printed value is reproduced (discrepancies run from 0.10 at statement 13 to 6.65 at the 9,9 rows); margins would be 1.85 for statement 13 and 1.60 for statement 15, a rank reversal, and all 29 would still be positive. This is an illustrative alternative, not a claim about what the authors intended or that the published column is wrong. Percentiles are used as printed. Separately, if ratings are integers and the median is the conventional one, the half-integer medians at statements 13, 17 and 28 imply an even number of responses for those rows (at most 30 of 31); this does not affect the fit.

The comparison rule appears on p. 61 of the [RAND/UCLA Appropriateness Method User’s Manual](https://aasm.org/wp-content/uploads/2017/07/RAND-UCLA-Method.pdf). It specifies 2.35 + 1.5 times the asymmetry index.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1007/s00592-024-02285-2) · [Source record](https://pmc.ncbi.nlm.nih.gov/articles/PMC11486792/)

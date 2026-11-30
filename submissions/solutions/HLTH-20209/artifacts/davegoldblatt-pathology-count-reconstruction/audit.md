# Under a four-category reading, the abstract's percentages fix one pathology-by-complication table, with chi-square 1.95 on 3 df

Sources: the abstract's Results paragraph. 917 patients operated January 2010 to December 2012, average follow-up 30 months, 159 complications (17.3%). Pathology shares are oncological 54.4% and degenerative 39.8%; incidences are trauma 22.2%, infectious 19.2%, oncology 18.4%, degenerative 15.3%. The abstract states 'No correlation was observed between the type of pathology and the complication incidence' without counts or a test.

Derivation: 54.4% and 39.8% of 917 each admit one integer, 499 and 365, leaving 53 patients. 18.4% of 499 and 15.3% of 365 each admit one integer, 92 and 56, leaving 11 of 159. If trauma and infectious make up the remaining 53 patients and 11 complications, an exhaustive search finds one split that rounds to 22.2% and 19.2%: trauma 6/27 and infectious 5/26. Against the pooled 159/917 = 17.34%, the Pearson chi-square of the 4-by-2 table is 1.95 on 3 df (5% critical value 7.81; p about 0.58). Expected complication counts for trauma and infectious are 4.7 and 4.5, so as a check the two were merged (11/53, expected 9.2): chi-square 1.87 on 2 df, p about 0.39.

The counts are a reconstruction, not observed data. They assume the four named pathologies cover all 917 patients and that the 159 complications are 159 distinct patients; the exact fit to 53 and 11 supports the first assumption but does not prove it, and if one patient can contribute several complications the chi-square does not apply. The oncology and degenerative counts (92/499, 56/365) follow from rounding alone and do not need the four-category assumption. The abstract does not say which test, if any, lay behind 'no correlation', so the statistic is consistent with that statement and does not reproduce an analysis. With 27 and 26 patients the trauma and infectious rates are imprecise, and a non-significant test is not evidence that rates are equal. Complications are those recorded during follow-up. Merging the two small groups is a post hoc sensitivity check. This says nothing about the checklist comparison, whose yearly denominators the abstract does not give.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1007/s00586-019-06203-x) · [Source record](https://pubmed.ncbi.nlm.nih.gov/31696338/)

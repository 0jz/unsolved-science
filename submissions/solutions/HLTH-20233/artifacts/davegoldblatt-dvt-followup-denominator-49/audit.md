# Three-month DVT outcome percentages in the 140-patient distal femur follow-up all sit on the 49 DVT patients, not on the subtypes the sentence names

Source: the review paragraph on outcome of DVT treatment (Zhang et al., 140 patients over 60 years with closed distal femoral fractures). Inputs are the overall incidence 35.0%, distal 53.1% and proximal 10.2%, and the four percentages reported after 3 months of anticoagulant therapy: 40.82%, 16.3%, 26.53% and 10.20%. Each is treated as a displayed rounded value at its printed precision.

Derivation: 35.0% of 140 fixes 49 with DVT. 53.1% and 10.2% fit only 26/49 and 5/49; 53.1% of 140 would be 74, more than the 49 with DVT, so the subtype shares are on the DVT group. The remainder is 18. Testing each outcome percentage against denominators 5, 18, 26, 49 and 140, only 49 yields whole counts: 20/49 = 40.82%, 8/49 = 16.3%, 13/49 = 26.53%, 5/49 = 10.20%. These sum to 46, leaving 3 of 49 with no status described in the review. If unchanged (20), recanalized (8) and distal-to-mixed (5) were all subsets of baseline distal, they would need 33 against 26 available, an excess of 7. Unchanged plus distal-to-mixed alone (25) would fit within 26.

Boundaries: the denominator is inferred from rounded percentages and only the five denominators named in the paragraph were tested. Multiples of 49 fit equally (for example 40, 16, 26 and 10 of 98), so the unit could be limbs or thrombi and not patients. Calling the remaining 18 'mixed' assumes proximal, distal and mixed are mutually exclusive and exhaustive, which the paragraph does not state. The counts describe status recorded at the 3-month assessment only; the 3 without a described status may be other outcome categories or lost to follow-up, and the paragraph does not say. Which baseline subtype each outcome count belongs to cannot be determined from the review, so no subtype-conditional rate is derived. Only the review's wording was examined; the original study's cross-tabulation was not available, and nothing here bears on treatment effect.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1111/os.13306) · [Source record](https://pmc.ncbi.nlm.nih.gov/articles/PMC9363729/)

# Conversion count of 15 does not match its printed 38.3% in the right-thoracotomy subgroup (3 patients unaccounted for)

Sources and inputs: abstract Results paragraph of the systematic review (8 studies, 54 patients). Printed values are 7 patients with preoperative detection (3 right approach, 4 left approach), 47/54 (87%) detected during right thoracotomy, 29 (61.7%) with primary anastomosis through the same approach, and 15 (38.3%) converted to left thoracotomy or esophageal substitution. The denominator for the last two figures is the 47-patient subgroup; the unit is patients pooled across studies.

Derivation: 7 + 47 = 54 and 47/54 = 87.0%, so the subgroup size is consistent. 29/47 = 61.70%, and 47 is the only denominator between 29 and 54 that displays 29 as 61.7%. 15/47 = 31.91%, not 38.3%; no integer denominator between 15 and 54 displays 15 as 38.3% (15/39 = 38.5%, 15/40 = 37.5%). At denominator 47 the only numerator displaying as 38.3% is 18, and 29 + 18 = 47. The printed counts leave 47 - 44 = 3 patients (6.4% of the subgroup) without a stated pathway. If 44 were the intended denominator the split would read 65.9% and 34.1%, which matches neither printed percentage.

This is an arithmetic reconciliation of the abstract only. It cannot say which number is the typographical one, or whether three patients had a third pathway that the full-text tables describe. The 18 is an illustrative value that restores consistency, not an observed count. Nothing here bears on the reported P values or on the comparative merits of the approaches; the proportions are pooled descriptive figures from case series, not treatment effects.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1016/j.jpedsurg.2015.10.043) · [Source record](https://pubmed.ncbi.nlm.nih.gov/26592954/)

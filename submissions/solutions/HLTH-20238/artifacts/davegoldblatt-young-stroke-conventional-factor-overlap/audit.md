# Table 1 fixes exactly two surplus co-occurrences among hypertension, hyperlipidemia and diabetes in the 38-patient group

Table 1 (risk factors, 15- to 45-year-old group) with denominator 38, confirmed by the text 'A total of 38 patients were between the ages of 15 to 45 years'. Inputs: conventional risk factors (HT, DM, HL) not found 27; HT 8; HL 3; DM 2; multiple risk factors 9. The printed percentages 71, 21, 8, 5 and 24 all reproduce on 38. The text states that 27 (71%) of the 38 'did not have the following conventional risk factors: hypertension (HT), diabetes mellitus (DM), or hyperlipidemia (HL)'.

Patients with at least one of HT, HL, DM = 38 - 27 = 11. Factor entries = 8 + 3 + 2 = 13. The surplus of 2 equals (patients with exactly two) + 2 x (patients with all three). Enumerating all non-negative assignments to the seven overlap cells gives 7 solutions, each with either two doubles and no triple or one triple and no doubles. Patients with exactly one conventional factor are 9 or 10. Hypertension as the only conventional factor is 6, 7 or 8 patients (15.8% to 21.1% of 38). The most patients who can hold two or more conventional factors is 2, so at least 9 - 2 = 7 of the multiple-factor patients have at most one conventional factor and must have at least one factor other than HT, HL or DM.

This assumes the 'not found' row is the exact complement of the union of the HT, DM and HL rows within the same 38 patients, and that all 38 were assessed for all three; the supplied text does not report how many had lipid or glucose testing. The bound on the 9 also assumes 'Multiple risk factors' means two or more recorded factors. The table does not define which factors that row counts, and the text reports findings outside the table rows (10 patients with potential cardiac causes, 3 with prolonged prothrombin time), so the other factor cannot be tied to particular rows. The table does not say which of the 7 overlap patterns occurred. These are marginal frequencies in a clinic and ward series without a comparison group, so nothing here measures risk or cause.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1016/j.jstrokecerebrovasdis.2008.11.004) · [Source record](https://pmc.ncbi.nlm.nih.gov/articles/PMC3557836/)

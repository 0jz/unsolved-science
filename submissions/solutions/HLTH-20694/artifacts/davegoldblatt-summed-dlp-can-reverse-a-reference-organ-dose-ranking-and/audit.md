# Summed DLP can reverse a reference organ-dose ranking, and CTDIvol can tie unequal organ doses

Synthetic benchmark with one fixed organ as the target in both pairs. In the mixed-region pair, A has two exams with DLP 1000 mGy·cm each and assigned reference organ doses of 2.1 mGy each. B has one exam in a different region with DLP 1000 mGy·cm and an assigned reference organ dose of 14 mGy. Summed DLP orders A above B, 2000 versus 1000 mGy·cm. Summed reference organ dose orders B above A, 14 versus 4.2 mGy, a ratio of 10/3. In the different-size pair, each patient has one exam with CTDIvol 10 mGy. The assigned reference organ doses are 15 and 7.5 mGy, a twofold difference that the tied index misses. All inputs are synthetic. The audit tests ranking against assigned references.

## Proposed acceptance rule

For each benchmark case, specify the organ and supply exam-level reference mean absorbed doses to that organ in mGy. Sum those doses within each patient. Compare submitted cumulative organ-dose estimates with the reference over prespecified mixed-region and same-index, different-size pairs. Score the number of correctly ordered pairs divided by the number of pairs with unequal reference totals. Count a submitted tie on an eligible pair as incorrect. Evaluate summed DLP on the mixed-region pairs and summed CTDIvol on the same-index pairs as index-only comparators.

[Publication](https://doi.org/10.1016/j.ejmp.2026.107218) · [Article record](https://pubmed.ncbi.nlm.nih.gov/42998655/)

Run `python3 check.py` to reproduce the worked example.

# Ocular allergy label audit: family membership, four classes, and five labels

Both examples are constructed from the abstract's Results. In a set of four ocular allergy cases, one from each proposed class, interpret the same output, “allergic conjunctivitis” for every case, under two explicitly defined rubrics. If the term denotes family membership and the question is whether each case belongs to that family, it scores 4/4 on this all-positive set. If the question is which of the four proposed classes each case belongs to, the term denotes class 1 and scores 1/4. The family-membership score gives no information about specificity. In a second set of five cases, one per grading label, swap only the acute and chronic predictions. With both mapped to class 1, the score is 5/5. With them graded separately, the score is 3/5. These examples test scoring rules and contain no patient data.

## Proposed acceptance rule

Declare whether the task grades family membership, four-class classification, or five-label classification. Document the meaning of ambiguous reference terms. For subtype scoring, re-adjudicate unresolved umbrella labels or exclude them and report the resulting denominator. For subtype accuracy, report a constant-label baseline and, if using independent uniform guesses, the corresponding expected accuracy of 1/4 or 1/5.

[Publication](https://doi.org/10.1111/j.1600-0420.1999.tb01164.x) · [Article record](https://pubmed.ncbi.nlm.nih.gov/10337423/)

Run `python3 check.py` to reproduce the worked example.

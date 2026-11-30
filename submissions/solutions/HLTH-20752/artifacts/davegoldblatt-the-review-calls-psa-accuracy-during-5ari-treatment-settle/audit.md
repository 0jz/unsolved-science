# The review calls PSA accuracy during 5ARI treatment settled, while ranking and fixed-threshold sensitivity can diverge

Counterexample 1 (constructed, uniform halving). Untreated values 2 and 3 in two men without cancer and 5 and 8 in two men with cancer, with an illustrative cut-off of 4. All four case-control pairs are correctly ordered and both cancers exceed the cut-off. Halve every value, as the abstract's roughly 50% reduction suggests: 1, 1.5, 2.5 and 4. Ordering is still perfect, so discrimination is unchanged, yet no value exceeds 4 and sensitivity at the unadjusted cut-off drops from 2 of 2 to 0 of 2. 'Accuracy maintained' and 'threshold rule preserved' are different statements.

Counterexample 2 (constructed, differential suppression). Untreated values 3 and 5 without cancer and 4 and 6 with cancer: 3 of 4 pairs are correctly ordered. Suppose treatment halves the non-cancer values (1.5, 2.5) but lowers the cancer values by only a quarter (3, 4.5). Now 4 of 4 pairs are ordered correctly, matching the abstract's claim that accuracy can increase. Doubling the treated cancer value 3 gives 6 against a true untreated 4, an overstatement by a factor of 3/2. The same mechanism that improves ranking makes the doubling correction biased, so a benchmark must say which property it scores.

Source locator: abstract, the sentence quantifying the PSA decrease and the closing sentence. Scope limit: all patient values, the cut-off and the differential-suppression pattern are illustrative constructions, not data from the cited trials. This is a statement about metric specification and carries no implication for clinical management.

## Proposed acceptance rule

Record the authors' closure conclusion. For a metric-level benchmark, prespecify case and control definitions, the discrimination metric, the threshold and equality rule, and any adjustment factor. Report pairwise discrimination, sensitivity among cases and specificity among controls before and after the specified adjustment, and vary the reduction assumptions in the simulation. Any claim of benchmark improvement requires comparison with the named public baseline.

[Publication](https://doi.org/10.5301/uro.5000070) · [Article record](https://pubmed.ncbi.nlm.nih.gov/25350562/)

Run `python3 check.py` to reproduce the worked example.

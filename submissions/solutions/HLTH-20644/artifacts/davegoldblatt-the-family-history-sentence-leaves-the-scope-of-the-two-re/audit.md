# The family-history sentence leaves the scope of the two-relative count unresolved

Reading A treats the sentence as matching a high-risk nmPC record that has either at least two relatives with a listed history or a personal history of prostate cancer before age 55. Reading B treats the early-onset history as another description of qualifying relative history and applies the two-relative minimum throughout. A synthetic high-risk nmPC record with documented personal onset at age 54 and zero relatives with any listed history matches A and fails B. Changing only the documented onset age to 55 makes both readings fail. A record with two relatives with listed histories and personal onset at 55 matches both. The first record reverses the correctness of a positive text-matching label depending on the grader's chosen reading. The latter two records check the boundary and the shared clause.

The relative-count and age thresholds come from the supplied sentence. The records and labels are constructed for text scoring.

## Proposed acceptance rule

For a benchmark of this sentence, publish the formal predicate, the placement of the two-relative minimum, the referent of the age threshold, and the supporting source passage. Until source evidence resolves the scope, flag records on which the two readings disagree as underdetermined and exclude them from single-label accuracy. Use the labels only to score text interpretation.

## Exact checks

- `(0 >= 2) || (54 < 55) = true`
- `0 >= 2 = false`
- `(0 >= 2) || (55 < 55) = false`
- `(2 >= 2) || (55 < 55) = true`
- `2 >= 2 = true`

[Publication](https://doi.org/10.23736/s2724-6051.22.05185-0) · [Article record](https://pubmed.ncbi.nlm.nih.gov/36629806/)

# Typical mycosis fungoides histology and regression do not distinguish induction from unmasking

The diagnosis counts sum to five. Construct two records with the same five exposed cases, the same typical histology and immunophenotype, and the same series-level regression after cessation. In one, the process began after exposure. In the other, exposure brought a pre-existing process to clinical attention. The abstract gives no patient-level evidence about when the underlying process began that would distinguish those records. For a separate synthetic scoring check, give all five cases both typical histology and individually documented regression. A forced binary rule that assigns lymphoma from histology gives five lymphoma labels. A rule that assigns reactive from regression gives five reactive labels. The rules agree on 0 of 5 cases.

If five independent cases sharing one regression probability p all regress, the probability of that result is p^5. At p = 1/2 it is 1/32, or 3.125%. At p = 3/5 it is 243/3125, or 7.776%. The one-sided 95% exact lower endpoint solves p^5 = 0.05 and is about 0.5493. This is a model check using five hypothetical individual outcomes. The abstract does not establish a population regression probability.

## Proposed acceptance rule

Record histology and immunophenotype, exposure timing, regression after cessation, rechallenge, follow-up duration, and evidence of pre-existing disease as separate case-level fields. Mark details reported only for the series as unavailable at case level. Score the evidence fields directly. Assign a causal class only when the record contains evidence that distinguishes the proposed explanations. Use a binomial confidence bound only when individual outcomes and the sampling assumptions are established.

## Exact checks

- `1+1+3 = 5`
- `(1/2)*(1/2)*(1/2)*(1/2)*(1/2) = 1/32`
- `(3/5)*(3/5)*(3/5)*(3/5)*(3/5) = 243/3125`
- `243*20-3125 = 1735`

[Publication](https://doi.org/10.1080/09546634.2019.1579889) · [Article record](https://pubmed.ncbi.nlm.nih.gov/30724650/)

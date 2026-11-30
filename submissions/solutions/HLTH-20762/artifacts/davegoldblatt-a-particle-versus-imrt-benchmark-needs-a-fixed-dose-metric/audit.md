# A particle-versus-IMRT benchmark needs a fixed dose metric and separate rules for dose sparing and escalation

Constructed planning examples in arbitrary units. The abstract reports none of these values. For one case and one organ at risk, the IMRT mean organ dose scores 24 on the declared comparison scale. The particle plan has a physical mean organ dose of 20. In this fixture, the target score meets the coverage requirement under both models. A weighting factor of 11/10 gives the particle plan a score of 22, which is 2 below the comparator. An effective organ-average factor of 13/10 gives 26, which is 2 above it. The plans are held fixed. The biologically weighted dose ranking reverses, so this fixture fails a claim requiring superiority under both models.

For the two aims, take an IMRT target score of 100 and organ score of 24. Use zero tolerance for the fixed target score or non-inferior organ score and require a strict improvement in the other score. Plan P scores 105 and 24, so it passes escalation and fails sparing. Plan Q scores 100 and 22, so it passes sparing and fails escalation. These are planning-score results only.

## Proposed acceptance rule

Before evaluation, publish the eligible adult head and neck planning cases, the fixed IMRT comparator for each case, the target and organ-at-risk metrics, the dose units, and the case aggregation rule. Prespecify each claimed aim. For dose sparing, require the declared improvement in organ-at-risk dose at comparable target coverage. For dose escalation, require the declared increase in target dose with organ-at-risk dose within a prespecified non-inferiority margin. Define improvement margins, coverage tolerances, and the range and setup scenarios in advance. For a biologically weighted claim, prespecify at least two weighting models and require the relevant pass rule to hold under both for a model-robust claim. Report results by model and scenario. A physical-dose claim uses the physical-dose endpoint and carries that scope in its label.

## Exact checks

- `20*11/10 = 22`
- `20*13/10 = 26`
- `24-22 = 2`
- `26-24 = 2`
- `105-100 = 5`
- `24-24 = 0`
- `100-100 = 0`

[Publication](https://doi.org/10.1016/j.otc.2025.09.002) · [Article record](https://pubmed.ncbi.nlm.nih.gov/41271291/)

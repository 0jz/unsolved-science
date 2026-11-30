# Identical plasma and urine activity data can support opposite renalase sequence-identity labels

In a constructed model, observed activity equals total protein amount times active fraction times activity per active unit. Each of the two samples contains 10 units of protein. In A, plasma and urine contain the same protein sequence with activity per active unit of 1 and active fractions of 1/5 and 4/5. The resulting activities are 2 and 8. In B, plasma and urine contain different protein sequences, both fully active, with activities per active unit of 1/5 and 4/5. The resulting activities are again 2 and 8. Total amounts and activities agree between A and B for each fluid, while sequence identity is true in A and false in B. A deterministic classifier given only those amounts and activities must produce the same answer in both scenarios and therefore cannot identify the sequence relationship in both.

The abstract supplies the identity and activation questions. All quantities and the activity model are constructed for the scoring test.

## Proposed acceptance rule

Define the level of molecular identity being scored and require independent evidence that distinguishes candidates at that level. Score activity claims against an activity endpoint. Include an identical-input pair with opposite sequence-identity labels to verify that activity-only inputs receive an undetermined identity result. Count a reproduced FAD similarity calculation as a screening result. Require independent support for a claim of cofactor presence.

## Exact checks

- `10*(1/5)*1 = 2`
- `10*(4/5)*1 = 8`
- `10*1*(1/5) = 2`
- `10*1*(4/5) = 8`

[Publication](https://doi.org/10.1134/s0006297910080018) · [Article record](https://pubmed.ncbi.nlm.nih.gov/21073414/)

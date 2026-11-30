# A benchmark for Cd, Hg, and Pb bonding trends must specify the property and score the three metals in the question

Constructed rank data. The abstract reports no measured or computed ordering. Give all four ligand–cation-form cells the hypothetical reference ordering Cd < Hg < Pb. Prediction P gives Zn < Cd < Hg < Pb in every cell. Prediction Q gives Pb < Zn < Cd < Hg in every cell. An exact-match rule that scores only Zn, Cd, and Hg against Zn < Cd < Hg gives both predictions 4/4. The rule for the title's metals gives P 4/4 and Q 0/4. The difference comes from Pb, which is part of the question.

Prediction R matches the Cd–Hg–Pb reference in three cells and reverses it in the thiourea cell for CH3M+. A pooled threshold of 3/4 passes R. The claim that the ordering holds across all four cells fails because that cell disagrees. These examples test the scoring rules for the two model ligands.

## Proposed acceptance rule

Before scoring, specify the binding property, units and sign convention, eligible model-system cells, reference data, tie handling, and fixed baseline. For an ordinal claim answering the title, score the ordering of Cd, Hg, and Pb within each covered ligand–cation-form cell against held-out reference data. Prespecify the pass threshold and report every cell result. Require a match in every covered cell for a claim that the ordering holds throughout that scope. State any narrower scope and any exceptions. Declare how Zn is used and report any scored Zn comparison separately. Limit a result on urea and thiourea to those model systems.

## Exact checks

- `4*2*2 = 16`
- `3*2*2 = 12`
- `2*2 = 4`
- `4/4 = 1`
- `0/4 = 0`
- `3/4 = 0.75`

[Publication](https://doi.org/10.1039/d2cp02459d) · [Article record](https://pubmed.ncbi.nlm.nih.gov/36043513/)

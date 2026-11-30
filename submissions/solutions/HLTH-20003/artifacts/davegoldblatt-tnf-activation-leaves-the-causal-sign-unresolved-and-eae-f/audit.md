# TNF activation leaves the causal sign unresolved, and EAE findings cannot establish the human ALS sign

In a constructed statistical example, D is a binary baseline disease indicator, T is a binary TNF-pathway signal, and Y is an arbitrary later progression score. In the observed data, T equals D. In one model Y equals D times (3 + T). In the other Y equals D times (5 − T). Both give Y = 0 when D = 0 and T = 0, and Y = 4 when D = 1 and T = 1. A screen given those observations receives identical inputs from both models. For the unobserved contrast holding D = 1 and setting T = 0, the first model predicts Y = 3 and the second Y = 5. Relative to 4, the directions are opposite. The numbers are hypothetical scores.

The abstract reports that anti-TNF antibodies showed protective effects in EAE and worsened disease in MS patients. A gate that translated the EAE direction directly to patients would give the wrong direction for the reported MS example. For ALS, the example tests the gate's inference rule and leaves the human effect unresolved.

## Proposed acceptance rule

For a claim about the human ALS direction, require an explicit causal contrast, a defined human population and outcome, and evidence that distinguishes opposing explanations in that population or supports a stated basis for transporting the result to it. Score disease-associated TNF observations and animal results on the claims those observations can test. Experimental confirmation and expert review should both leave the human sign unresolved when the evidence remains compatible with both directions.

## Exact checks

- `0*(3+0) = 0`
- `0*(5-0) = 0`
- `1*(3+1) = 4`
- `1*(5-1) = 4`
- `1*(3+0)-4 = -1`
- `1*(5-0)-4 = 1`

[Publication](https://doi.org/10.1159/000049024)

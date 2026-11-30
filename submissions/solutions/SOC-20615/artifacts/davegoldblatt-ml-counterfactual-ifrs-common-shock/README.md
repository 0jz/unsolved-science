# A treated-only forecast can confound an IFRS effect with a contemporaneous shock

The article describes using machine learning to forecast the outcome path in the absence of an intervention and comparing that forecast with the observed outcome to estimate a causal effect. The IFRS setting and all values below are constructed to test that comparison.

Consider two constructed worlds with the same pre-adoption history for mandatory IFRS adopters. In both, a model using pre-adoption data forecasts a cost of capital of 8.5% for the adoption period, and the observed cost of capital is 8.0%. The treated forecast gap is therefore −0.5 percentage points in both worlds. Use the same forecasting procedure for a contemporaneous comparison group that does not adopt during the window. Its forecast is 9.0% in both worlds. Assume adoption has no spillovers and any concurrent shock adds the same number of percentage points in both groups.

- **World A.** The comparison group realizes 9.0%, giving a forecast error of zero. The adjusted gap is −0.5 − 0 = −0.5 percentage points. Accept the attribution of the full treated gap to IFRS adoption in this world.
- **World B.** A shared shock lowers both groups’ cost of capital by 0.4 percentage points. The comparison group realizes 8.6%, giving a forecast error of −0.4 percentage points. The adjusted gap is −0.5 − (−0.4) = −0.1 percentage points. Reject the attribution of the full treated gap to IFRS adoption in this world.

The adopters have the same observed history and outcome in both worlds. Their forecast gap alone leaves the two causal effects observationally indistinguishable.

The subtraction recovers the effects in these constructed worlds because, absent adoption, the groups have the same additive forecast error and the comparison group is unaffected by adoption. Applying that assumption to actual IFRS adopters would require separate evidence.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `8.0 - 8.5` | `-0.5` | `-1/2` |
| `9.0 - 9.0` | `0` | `0` |
| `8.6 - 9.0` | `-0.4` | `-2/5` |
| `-0.5 - 0` | `-0.5` | `-1/2` |
| `-0.5 - (-0.4)` | `-0.1` | `-1/10` |

### Evidence locations

- Article search phrase “werden dann mit der tatsächlichen Entwicklung verglichen”.
- Article search phrase “um den kausalen Effekt der Intervention zu schätzen”.

[Catalog source](https://doi.org/10.1007/s41471-020-00086-1) · [Full text](https://epub.ub.uni-muenchen.de/73080/1/Sellhorn2020_Article_MachineLearningUndEmpirischeRe.pdf)

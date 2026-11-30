# What the overall launch probability conceals

Paul et al., Figure 2, specifies eight transition probabilities and eight costs per project entering a phase. For one expected launch, the required entries at phase j equal the reciprocal of the product of success probabilities from j through launch. Multiply by the phase's per-entry cost and add across phases. This reconstructs the authors' rounded $873m direct cost.

Hold the overall launch probability, the initial number of starts, every per-entry cost and all transitions outside phases II/III fixed. Multiply phase II success by f and divide phase III success by f. Every phase except III has unchanged expected entries. Phase III entries and spending rise by the factor f. Thus the direct cost changes by exactly (f−1) × 150/(0.70 × 0.91) million dollars. Moving some attrition earlier can save money at identical overall experimental success. A benchmark scoring launch yield alone would tie these pipelines.

| Phase II success | Phase III success | Direct cost change per launch, $m |
|---:|---:|---:|
| 0.272 | 0.875 | −47.096 |
| 0.340 | 0.700 | 0 |
| 0.425 | 0.560 | +58.870 |

Run `python3 verify.py` here to recompute the levels, validate unchanged stage entries, and check the identity using rational arithmetic. All eight input probabilities and costs come from Figure 2. These are counterfactuals in the authors' 2010 steady-state economic model. They measure direct spending and leave aside capital costs, development time, clinical benefit and the feasibility of a particular intervention. [Original paper](https://doi.org/10.1038/nrd3078) · [Figure 2 in the article PDF](https://gwern.net/doc/statistics/decision/2010-paul.pdf)

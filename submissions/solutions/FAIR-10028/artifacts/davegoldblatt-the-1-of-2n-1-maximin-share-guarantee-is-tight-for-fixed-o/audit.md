# The 1-of-(2n−1) maximin-share guarantee is tight for fixed-order round-robin

Let all n agents value each of n−1 large goods at n and each of n(n−1) small goods at 1. Each agent's total value is 2n(n−1). There are n²−1 goods, so the last position in any fixed cyclic order receives n−1 picks. The large goods are exhausted before its first pick, giving that position value n−1. For 2n−1 bundles, use n−1 large singletons and n groups of n−1 small goods. This attains minimum n−1. A larger integer minimum would require total value at least n(2n−1), which exceeds the available total by n. For 2n−2 bundles, use the same singletons and n−1 groups of n small goods. Every bundle attains the average n, so the share is exactly n. At n = 3 the round-robin values are (5,5,2), against shares of 2 for five bundles and 3 for four. On the same goods, the bundles {3,1}, {3,1}, and {1,1,1,1} each attain the three-bundle average of 4. The instance thus isolates the loss from the picking procedure.

## Acceptance rule

Record N(3) = 4 as a deduction from the catalog's lower bound and the matching upper bound. Label 2n−1 as the smallest denominator guaranteed by sincere fixed-order round-robin for all instances. For a proposed allocation at a smaller denominator, check the agents' shares directly. A failed picking order leaves the instance's feasibility undecided.

Run `python3 check.py` to reproduce the numerical example.

[↑ Aigner-Horev, Elad; Segal-Halevi, Erel (2022). "Envy-free matchings in bipartite graphs and their applications to](https://arxiv.org/abs/1901.09527) · [1 2 Kurokawa, David; Procaccia, Ariel D.; Wang, Junxing (2018-02-01). "Fair Enough: Guaranteeing Approximate Maximi](https://doi.org/10.1145/3140756)

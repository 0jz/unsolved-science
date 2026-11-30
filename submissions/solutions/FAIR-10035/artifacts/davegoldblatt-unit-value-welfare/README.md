# Price one for EF1 with unit-valued approvals

The price-of-fairness question compares maximum utilitarian welfare with and without EF1. For raw unit-valued approvals the unconstrained welfare optimum is the number of objects with at least one approver.

Among welfare-optimal allocations minimize the sum of squared own utilities. If i envies j even after removal of a most-valued good, i approves at least uᵢ+2 goods in j’s bundle. A welfare optimum must assign each of those goods to someone who also approves it; hence uⱼ≥uᵢ+2. Moving one such good to i preserves total welfare and decreases the sum of squares, a contradiction.

This is the binary specialization of the convex-minimization characterization of Benabbou et al. Common-scale binary utility matters. If agents approve different numbers of goods and each utility is separately normalized, the transfer need not preserve welfare. The calculation certifies the regular normalized subclass as well as the raw unit-value model.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Min-square welfare-optimal allocations checked: 4096
```

[Source 1](https://arxiv.org/abs/2003.07060) · [Source 2](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_fair_division#Price_of_fairness)

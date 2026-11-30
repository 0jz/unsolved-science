# Two-agent contiguous EF1 with a specified removable boundary item

Bilò et al. study connected EF1 allocations on item graphs. For two agents with a fixed path order, the following cut-and-choose implementation makes the witness item explicit.

Take the first prefix reaching half the cutter’s total. The prefix boundaries immediately before and after its last item bracket the half total. Use the nearer boundary. The gap between bundle values is at most the crossing item’s value, and that item belongs to the more valuable bundle. Its removal preserves connectivity. Let the other agent choose her preferred side. A zero-value cutter accepts every cut.

This gives a linear scan in the explicit path. The comparison depends on nonnegative additive valuations, and empty bundles are allowed as in the check.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Cutter profiles checked: 21844 ; [2,7,1] returns (prefix length, zero-based witness): (1, 1)
```

[Source 1](https://arxiv.org/abs/1808.09406) · [Source 2](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_fair_division#Contiguous_EF1_allocation)

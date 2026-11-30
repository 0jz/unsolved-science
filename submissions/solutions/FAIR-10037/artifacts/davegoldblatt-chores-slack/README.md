# A sharp extra slack bound for PROPx with identical chore costs

Li, Li and Wu study PROPx allocations of chores. For equal entitlements and common additive costs the descending greedy schedule gives a quantitative margin after removing a chore.

Choose a last-assigned chore of cost x in the bundle. Before receiving it, its agent had minimum load L−x. The average load at that time was at most (T−x)/n since x was still unassigned. Every other chore in the bundle costs at least x. For sharpness, give n agents n+1 unit-cost chores. The agent with two chores attains equality.

The stronger bound uses identical nonnegative costs. The original existence result covers more general preferences and entitlements.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Cost multisets × agent counts: 5144 ; equality examples verified for n=2 through 5
```

[Source 1](https://arxiv.org/abs/2103.11849) · [Source 2](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_fair_division#Existence_of_Pareto-efficient_PROPx_allocation_of_bads)

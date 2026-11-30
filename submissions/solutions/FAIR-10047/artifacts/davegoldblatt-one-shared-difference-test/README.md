# Exact envy-free completion by splitting one designated item

The catalog asks about three agents with at most one shared object. Bismuth et al. distinguish shared objects from the number of extra recipients. Fix a candidate item g and an allocation of all remaining items. Let bᵢⱼ be agent i’s value for j’s fixed bundle and vᵢ her value for all of g.

For vᵢ>0, envy-freeness requires xᵢ≥xⱼ+(bᵢⱼ−bᵢᵢ)/vᵢ. For vᵢ=0, require bᵢᵢ≥bᵢⱼ directly. Initialize every xᵢ lower bound at zero. A positive-weight cycle makes the system infeasible. Otherwise longest path lengths from a zero source give its coordinatewise least nonnegative solution. Its sum must be at most one. This suffices: add the same amount (1−sum x)/n to each coordinate to fill the item, preserving all differences. Trying every g and integral assignment gives an exact finite search.

This is polynomial for each fixed integral assignment, not a polynomial-time solution to the full decision problem. The independent check enumerates intersections of the constraints with the two-dimensional share simplex for three agents.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Exact simplex comparisons: 800; feasible: 140 infeasible: 660
```

[Source 1](https://pure.rug.nl/ws/files/1107864219/978-3-031-71033-9_6.pdf) · [Source 2](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_fair_division#Runtime_complexity_of_fair_allocation_with_bounded_sharing)

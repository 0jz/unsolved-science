# Exact PROPx cutoff for one heavy good and n−1 identical light goods

Under goods-PROPx, each agent who falls below the proportional share must reach it after adding any one outside good. This is the goods convention; the source also compares removal of an owned chore.

Put Q=(H+n−1)/n. If H≤n+1 give one item to each agent: the heavy recipient reaches Q, and a light recipient can add any outside good worth at least one to reach Q≤2. If H>n+1 then Q>2; an empty agent fails by adding an outside light good. Thus n agents must each receive one of the n goods. A light recipient can add another agent’s light good, still reaching only 2. This proves necessity.

This is a family classification for identical valuations, equal shares, complete allocation and n≥3. It gives a boundary control with no zero-valued items.

Run `python3 verify.py` in this directory. The reproducible output is

```text
For n=3, H=4 / H=5: True False
```

[Source 1](https://arxiv.org/abs/2103.11849) · [Source 2](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_fair_division#Existence_of_Pareto-efficient_PROPx_allocation_of_bads)

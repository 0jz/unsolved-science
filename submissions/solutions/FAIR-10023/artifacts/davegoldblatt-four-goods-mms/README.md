# Exact maximin-share allocation with one more good than agents

The card concerns the achievable maximin-share ratio for three agents. Consider the n+1-item regime, where a partition with no empty bundles has exactly one doubleton. This yields an explicit profile-by-profile optimum and an allocation using only favorite-item queries.

For any one agent sort item values x₁≤x₂≤x₃≤…. Pairing the two smallest items gives MMS=min(x₁+x₂,x₃). No split improves it: at least one of the three smallest is a singleton and, unless the two smallest are paired, one of those two is a singleton. In any picking order each of the first n−1 agents chooses while at least three goods remain, so obtains ≥x₃. The final agent gets two goods, worth at least x₁+x₂.

The stronger few-item existence literature already covers this case (see the IJCAI 2023 paper linked below). The elementary algorithm here allows ties and zero values. It handles n≥2 and n+1 goods; it does not set the unrestricted three-agent approximation ratio.

Run `python3 verify.py` in this directory. The reproducible output is

```text
All MMS values and all possible last-pair and three-remaining choices checked at n=2,3,4,5 with values 0–3.
```

[Source 1](https://www.cs.cmu.edu/~arielpro/15896s15/docs/paper12b.pdf) · [Source 2](https://www.ijcai.org/proceedings/2023/306) · [Source 3](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_fair_division#2._Cardinal_approximation)

# Sharp binary-value round-robin guarantee for each turn position

For additive binary values, an agent’s n-bundle maximin share is floor(d/n), obtained by balancing desirable goods. The catalog identifies round robin as a sufficient allocation. Keeping the agent’s turn position gives a stronger bound on individual outcomes.

Before the jth pick of the kth agent at most (j−1)n+k−1 items have been removed. Whenever this is less than d, a desirable item remains. With common favorite items the agents remove all d before any unwanted item, giving equality for every k. Averaging this lower bound over a uniform permutation sums to d/n, independently of the preferences of others.

The guarantee assumes sincere choices among remaining goods, equal entitlements and 0/1 additive utility. The expectation is over order only.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Heterogeneous profiles checked: 4096 ; n=5, d=7 guarantees: [2, 2, 1, 1, 1]
```

[Source 1](https://www.cs.cmu.edu/~arielpro/15896s15/docs/paper12b.pdf) · [Source 2](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_fair_division#3._Ordinal_approximation)

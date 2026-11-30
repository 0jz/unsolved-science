# A smallest friend–enemy profile separating core from strict-core stability

The authors study both core and strict-core verification under friend-oriented preferences. Fix a directed friend relation. Every other agent is an enemy. Compare coalitions lexicographically by number of friends, then negative number of enemies. The two blocking definitions agree on coalitions without indifferent members.

Enumerate unlabeled partitions and all directed friendship graphs by increasing number of agents. For each potential deviating coalition evaluate every member relative to their current bundle. A strict-core blocker requires all comparisons weak and at least one strict. An ordinary core blocker requires all comparisons strict. Stop at the first strict-core-only example, having exhausted all smaller sizes.

This tests the predicates underlying the paper’s complexity results. The returned witness concerns directed friendship and equal treatment of each friend and enemy. The finite search gives no complexity-class separation.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Minimum agents: 3 friend lists: [[1, 2], [0], [0]] partition: [[0, 2], [1]] weak blocker: [0, 1]
```

[Source 1](https://arxiv.org/abs/2203.09655) · [Source 2](https://doi.org/10.48550/arxiv.2203.09655)

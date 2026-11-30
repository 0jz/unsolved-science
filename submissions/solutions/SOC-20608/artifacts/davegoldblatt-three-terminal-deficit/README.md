# Exact least-core subsidy and tolerance in a directed three-terminal network

Moulin discusses the failure of stand-alone cost constraints for network optimization games. Use a directed Steiner service network: the root buys access for cost 1 to each of three optional relay nodes. Each relay has free outgoing arcs to a different pair of terminals.

Every singleton and pair costs one; all three cost two. The three pair constraints, summed, count each charge twice. With charges totaling 2, at least one pair pays at least 4/3. Charging 2/3 per terminal witnesses the minimum additive coalition tolerance 1/3. With unrelaxed pair constraints the maximum total charge is 3/2, attained at equal charges of 1/2. The remaining 1/2 must come from outside.

The two quantities solve different allocation problems. No general result for all directed or undirected cost games is implied.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Cost 2; least additive tolerance 1/3 minimum outside subsidy 1/2
```

[Source 1](https://doi.org/10.1142/s021919891340001x)

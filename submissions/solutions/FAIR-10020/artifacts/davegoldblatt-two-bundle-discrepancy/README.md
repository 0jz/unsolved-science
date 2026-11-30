# Exact two-agent maximin-share certificates from attainable subset sums

Procaccia and Wang define the maximin share using the least valuable bundle in an optimal partition. This check addresses one agent’s two-bundle computation, before any interpersonal allocation.

Let S be the value of all goods and R the attainable subset sums. The best smaller bundle has value max{t in R: 2t≤S}. Consequently S−2MMS is the minimum absolute signed partition discrepancy. A reachable-sums bitset begins at bit zero and updates by OR with a shift by each item value. Exhaustive two-way partitions independently test the dynamic program.

Runtime is pseudo-polynomial in the sum of integer values. The algorithm leaves the binary-encoded NP-hardness statement intact.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Multisets checked: 461 ; for [8,7,6,4] MMS and discrepancy: (12, 1)
```

[Source 1](https://www.cs.cmu.edu/~arielpro/15896s15/docs/paper12b.pdf) · [Source 2](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_fair_division#1._Computational_complexity)

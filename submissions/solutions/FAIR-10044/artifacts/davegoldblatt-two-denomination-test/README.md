# An exact modular test for equal division of two item denominations

When all agents agree on item values, proportionality and envy-freeness both require equal value per agent. Restrict the bounded-sharing decision with k=0 to positive integer denominations a,b and multiplicities A,B.

Check divisibility of total value by n. After dividing a,b and the equal target Q by gcd(a,b), the equation ax+by=Q restricts x to one residue x0 modulo b. Its nonnegative solutions use x=x0+bt, with integer t in [0,U]. Across n bundles the required number A of first-denomination items is possible exactly if A−nx0 is divisible by b and falls in [0,nbU]. All integer sums in this interval of t-values are attainable. Total value then forces the second item count.

Complexity is polynomial in the bit lengths of the counts and values using the extended Euclidean algorithm. More than two denominations and nonidentical agents are outside this test.

Run `python3 verify.py` in this directory. The reproducible output is

```text
DP comparisons: 11664 ; large packed instance: True
```

[Source 1](https://pure.rug.nl/ws/files/1107864219/978-3-031-71033-9_6.pdf) · [Source 2](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_fair_division#Runtime_complexity_of_fair_allocation_with_bounded_sharing)

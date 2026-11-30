# Three-agent classification when the largest item reaches the equal share

The bounded-sharing problem counts objects with several recipients. Bismuth et al. describe known results for identical valuations. This subclass admits a direct packing construction, including weights exactly at the threshold.

Let Q=T/3. If two goods exceed Q, both must be shared. Otherwise reserve a largest item of value at least Q. Pack the others in capacity-Q bins by first-fit. They total at most 2Q, and each fits alone. Four nonempty bins are impossible: each pair of bin loads sums to more than Q, since the first item opening the later bin did not fit in the earlier one. Pair the four bins to contradict total ≤2Q. Give each bin to one agent and distribute the reserved item to fill precisely the remaining gaps.

Values are positive and identical; division of the reserved object is unrestricted. The source treats the broader decision problem. Here only the single-large-item regime is classified.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Independent exhaustive allocations matched on 431 multisets
```

[Source 1](https://pure.rug.nl/ws/files/1107864219/978-3-031-71033-9_6.pdf) · [Source 2](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_fair_division#Runtime_complexity_of_fair_allocation_with_bounded_sharing)

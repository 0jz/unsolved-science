# Recovering overlap between exploration and exploitation from the published imbalance measure

Table 1 of the pandemic-patent study reports means of 1.48 for exploration E, 43.54 for exploitation X and 42.33 for the variable displayed as |E−X|. The fourth mean reported for their product is a separate statistic.

For observations on a common sample, min(E,X)=(E+X−|E−X|)/2. Likewise (E−X) positive part equals (E−X+|E−X|)/2. Infer both means and conservatively propagate independent two-decimal rounding. Because the positive-part mean is strictly positive, at least one observation has exploration exceeding exploitation.

The identity applies to the nonnegative variables as displayed and their common observation weights. It describes overlap in levels, without assigning causal effects to either patent strategy.

Run `python3 verify.py` in this directory. The reproducible output is

```text
mean minimum point and closed rounding envelope: 1.345 1.3375 1.3525
mean positive part E-X point and closed rounding envelope: 0.135 0.1275 0.1425
```

[Source 1](https://clok.uclan.ac.uk/id/eprint/45518/1/J%20of%20Product%20Innov%20Manag%20-%202023%20-%20Christofi%20-%20Tackling%20pandemic%E2%80%90related%20health%20grand%20challenges%20%20The%20role%20of%20organizational.pdf) · [Source 2](https://doi.org/10.1111/jpim.12662)

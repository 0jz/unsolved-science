# How many scheduled dyadic diaries can supply a recognized event?

The study followed 107 couples for three weeks. One partner described an event and the other rated recognition. It reports mean couple-wise compliance of 89% and 97% recognition of described events.

Use a two-stage accounting identity for a scheduled couple-day. With equal scheduled days per couple, the mean couple completion rate equals the pooled rate. If recognition is measured among all completed pairs with an event, and each completed pair supplies one event, multiply the two rates. Bound the yield allowing nearest-integer rounding of both percentages. If only a fraction e of completed pairs supply an eligible recognition response, multiply by e too; this distinguishes the two denominators.

The result is a conditional throughput calculation, not a reconstructed count. The abstract does not establish that every completed day had an eligible event, or that recognition used day weights. No imputation of omitted dyads or events is made.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Scheduled opportunities 2247
Matched percent 86.33 unrecognized 2.67 incomplete 11.0
Rounding-only envelope, percent 85.4025 87.2625
If 90% of complete pairs are eligible, percent matched 77.697
```

[Source 1](https://doi.org/10.1111/pere.70074)

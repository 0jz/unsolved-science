# Bounds on reciprocal rank for date-valid German tax retrieval

The LeckerMath registry, version 1.1.1, reports 81.1% at rank one and 97.2% in the top ten on 281 questions. Rule A accepts the provision version in force on the question date.

Enumerate integer counts compatible with rounding to one decimal. Allocate the 45 middle hits to rank 10 for the lower endpoint and rank 2 for the upper endpoint. The eight top-ten misses contribute zero for truncated MRR@10. For untruncated MRR, each can contribute at most 1/11. These bounds retain the exact benchmark denominator.

This checks the author’s published aggregate ranking metrics. It does not assess legal correctness of generated text or accuracy on unseen cases.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Rank 1 / 2–10 / outside ten: 228 45 8
MRR@10 range 0.827402 0.891459
Untruncated MRR upper endpoint 0.894047
```

[Source 1](https://leckermath.de/kf2.html) · [Source 2](https://doi.org/10.5281/zenodo.23949486)

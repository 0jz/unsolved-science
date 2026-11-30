# Exact residual risk when an auditing policy inspects only the top scores

The process-auditing survey separates selective inspection from process representation and learning. Test a logged, score-prioritized audit under a fixed inspection budget. Suppose all four unsurfaced mistakes lie among 80 events below the deterministic cutoff.

A deterministic high-score audit can miss all four. If m more distinct tail events are sampled uniformly without replacement, the exact miss probability is C(76,m)/C(80,m). Inverting the hypergeometric tail gives the smallest extra sample attaining 95% detection in this configuration. This differs from treating inspections as independent draws with replacement.

This is a finite-population audit design control with synthetic counts; no assumptions about the article’s empirical error prevalence are made.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Detection for 16 extra checks: 59.8265 %
Minimum extra checks for 95% detection: 42
```

[Source 1](https://doi.org/10.3390/make8080234)

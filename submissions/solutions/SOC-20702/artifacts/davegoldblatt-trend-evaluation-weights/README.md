# Recover corpus-weighted expert agreement from the GALENOS survey design

The model classified 165 of 973 topics as trending. The expert survey sampled ten topics per predicted class. The article describes expert disagreement and the absence of ground truth.

Let a and b be the within-predicted-class average expert agreement scores in [0,1], using the same response aggregation rule. The balanced mean is (a+b)/2. The poststratified estimate is (165a+808b)/973. Their difference is (1/2−165/973)(a−b); its maximum absolute value occurs at opposite class endpoints. The calculation also recovers the unequal sample inclusion rates.

This is a design-based conversion for a chosen agreement measure and sampled experts. It supplies no observed expert accuracy. Nonresponse, annotator weighting and expert disagreement need separate treatment.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Inclusion probabilities by predicted class: 2/33 5/404
Maximum absolute discrepancy: 33.0421 pp
If agreement is 0.9 vs 0.6, equal-class and corpus estimates: 0.75 0.6509
```

[Source 1](https://mentalhealth.bmj.com/content/29/1/e302379) · [Source 2](https://doi.org/10.1136/bmjment-2025-302379)

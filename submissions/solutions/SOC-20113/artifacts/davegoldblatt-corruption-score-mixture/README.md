# How clean and corrupted evaluation conditions change the reported fusion advantage

The affective-computing review describes common-protocol reimplementations and a case study using synthetic 50% single-modality corruption. It reports clean margins of 1.6 and 13.0 weighted-F1 points, a 6.3-point drop for the confidence-aware method, and drops of 18–20 points for comparators.

For a fixed comparator and matched dataset, the corrupted-condition advantage equals the clean advantage plus the comparator drop minus the new-method drop. Under the published range for comparator losses, bound the margin at the two endpoints. Also bound an explicitly macro-averaged deployment score assigning one quarter of its weight to the corrupted evaluation condition.

This tests the algebra of matched contrasts in the paper’s summary, not a rerun on MELD or CMU-MOSEI. A weighted average of condition-level F1 values differs from F1 computed on pooled predictions. No uncertainty interval or real-sensor robustness is inferred.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Clean baseline gap 1.6 corrupted endpoints 13.3 15.3 25%-weighted endpoints 4.525 5.025
Clean baseline gap 13.0 corrupted endpoints 24.7 26.7 25%-weighted endpoints 15.925 16.425
```

[Source 1](https://www.svedbergopen.com/index.php/ijaiml/article/download/2058/1306) · [Source 2](https://doi.org/10.51483/ijaiml.6.10s.2026.2022-2033)

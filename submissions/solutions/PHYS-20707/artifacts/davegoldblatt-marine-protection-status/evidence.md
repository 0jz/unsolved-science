# Recalculating ocean coverage by protection status from the 2024 assessment

The ocean-sustainability article refers to the 30-by-30 objective. The marine analysis in the 2024 Protected Planet Report offers a dated comparison of three operational definitions. Dividing 2.8% by 8.4% gives 0.333, while 5.7% divided by 8.4% gives 0.679. These calculations use already rounded global totals. The report notes that approximately 90% of total reported MPA area had been assessed under the MPA Guide at the time. The ratios describe evidence and designation at that date and are not an estimate of protected-area effectiveness or current ocean coverage.

## Reproduce

Run with Python 3.

```python
reported,active,high=8.4,5.7,2.8
print("active/reported:",round(active/reported,3),"fully or highly protected/reported:",round(high/reported,3))
```

Output:

```text
active/reported: 0.679 fully or highly protected/reported: 0.333
```

[Grand challenges in ocean sustainability](https://doi.org/10.3389/focsu.2023.1050165) · [Protected Planet Report 2024, marine protection-level assessment](https://digitalreport.protectedplanet.net/?chapter=4) · [Full source](https://www.frontiersin.org/articles/10.3389/focsu.2023.1050165/pdf)

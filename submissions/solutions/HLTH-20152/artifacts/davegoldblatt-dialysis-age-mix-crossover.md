# An age-mix reversal in reported dialysis mortality proportions

Kucirka and colleagues report death proportions during study follow-up of 27.6% and 14.2% (Black and White patients aged 18–30), and 76.1% and 79.7% (aged 71–80). Let w be the fraction aged 18–30 in a hypothetical population consisting only of these two age groups, with the same weights for both comparisons. The standardized difference in percentage points is 13.4w−3.6(1−w). Its sign changes at w=3.6/17. For example, w=0.10 gives −1.90 points and w=0.40 gives +3.20 points using exactly the same four observations.

If each displayed percentage can differ from its unrounded value by 0.05 points, the young contrast ranges from 13.3 to 13.5 points, and the magnitude of the older contrast ranges from 3.5 to 3.7. Monotonicity of the crossover in each contrast places the crossover between 20.59% and 21.76%. This compares descriptive follow-up proportions in two selected strata. It does not reconstruct the national age distribution, account for different follow-up times, or explain disparities. The paper separately estimated adjusted competing-risk models. A benchmark for a fixed time horizon needs the corresponding age-specific cumulative incidence estimates.

## Reproduce the calculation

Run with Python 3 and its standard library.

```python
young, older = 27.6-14.2, 76.1-79.7
for w in (0.1, 0.4):
    print(w, w*young+(1-w)*older)
cross = -older/(young-older)
low, high = 3.5/(3.5+13.5), 3.7/(3.7+13.3)
assert low < cross < high
print(low, cross, high)
```

## Sources

- https://doi.org/10.1001/jama.2011.1127
- https://doi.org/10.3389/fpubh.2013.00003

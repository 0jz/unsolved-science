# DBD temperature benchmarks need a defined spatial target

In a synthetic absolute-error benchmark, hold the reactor, axial station, and operating point fixed. The candidate predicts 340 K and the baseline predicts 320 K. If the reference is a wall reading of 310 K, their absolute errors are 30 K and 10 K, so the candidate loses. If the reference is a center reading of 345 K, their errors are 5 K and 25 K, so the candidate wins. Only the reference definition changes. This exercises the card's requirement to beat a baseline. All temperatures and predictions are constructed. The abstract supports the distinction between the reference quantities and supplies no numerical temperatures.

## Proposed acceptance rule

For temperature prediction benchmarks, specify the target quantity, axial position or averaging interval, measurement method or simulation-derived averaging definition, and reactor operating conditions. Score the candidate and baseline against the same reference quantity at matched conditions. Classify the source under plasma science or plasma catalysis.

## Exact checks

- `abs(340-310) = 30`
- `abs(320-310) = 10`
- `abs(340-345) = 5`
- `abs(320-345) = 25`

[Publication](https://doi.org/10.1088/1361-6595/adcb6a)

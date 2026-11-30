# How much does prior stroke prevalence change a transported ARTESiA estimate?

The ARTESiA subgroup report gives 3.5-year absolute reductions in stroke or systemic embolism of 7 percentage points (95% CI 2 to 12) for participants with prior stroke/TIA and 1 point (0 to 3) for those without. Of 4,012 randomized participants, 346 had that history. If these two stratum-specific contrasts transport unchanged, direct standardization to prior-event share p gives 1+6p points. At the trial's enrolled mix this gives 1.517 points from the rounded inputs. At p=0.25 it gives 2.50 points.

For a descriptive two-point reference value, the rounded point estimates cross at p=1/6. To check how much precision survives rounding, write the actual subgroup differences as a∈[0.5,1.5] and b∈[6.5,7.5]. The mixture (1−p)a+pb can lie anywhere between 0.5+6p and 1.5+6p. Its crossover therefore ranges from 1/12 to 1/4. These are reporting-precision limits, distinct from sampling uncertainty. The target percentage was chosen to audit numerical sensitivity. It has no clinical decision status. A different endpoint, comparator, patient mix within strata or follow-up policy requires a separate analysis.

## Reproduce the calculation

Run with Python 3 and its standard library.

```python
from fractions import Fraction as F
mix = F(346, 4012)
print(float(1+6*mix), float(1+6*F(1, 4)))
cutoffs = [(2-a)/(b-a) for a in (F(1, 2),F(3, 2)) for b in (F(13, 2),F(15, 2))]
assert (min(cutoffs),max(cutoffs)) == (F(1,12),F(1,4))
print(min(cutoffs),max(cutoffs))
```

## Sources

- https://pubmed.ncbi.nlm.nih.gov/39862882/
- https://doi.org/10.1016/j.ijcard.2024.132921

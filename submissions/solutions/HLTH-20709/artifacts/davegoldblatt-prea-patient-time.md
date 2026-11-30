# When does a shorter specialist consultation shorten a patient visit?

The randomized trial reports mean specialist consultations of 3.14 minutes with independent PreA versus 4.41 minutes without it. Consider first a patient attending the entire consultation in each arm. If added serial patient time is x and other pathway times remain equal, the change in visit duration is x−1.27 minutes. This identity uses the common patient-facing consultation interval. It does not treat a clinician's off-visit work as patient waiting time.

For an illustrative four-minute intake and o minutes of overlap with a wait that otherwise occurs, x=4−o. At zero overlap the visit lengthens by 2.73 minutes; at three minutes of overlap it shortens by 0.27 minutes. Break-even occurs at 2.73 minutes of overlap (68.25% of the hypothetical intake). If queues themselves change, add the between-arm difference in residual wait after removing the overlap already counted. A timestamp audit needs separate fields for arrival, start/end of intake, readiness to see the specialist, entry to consultation, exit and attrition. This two-schedule witness evaluates identifiability from the published consultation means; it does not estimate the trial's mean end-to-end effect.

## Reproduce the calculation

Run with Python 3 and its standard library.

```python
from fractions import Fraction as F
saved = F(441,100)-F(314,100)
intake = F(4)
for overlap in (0,3):
    print(float(intake-overlap-saved))
print(float((intake-saved)/intake))
assert intake-3 < saved < intake
```

## Sources

- https://doi.org/10.1038/s41591-025-04176-7
- https://doi.org/10.21037/jmai-2026-0103

# When can a one-gigayear globular-cluster age difference be resolved?

The review explicitly says coeval ages cannot yet be ruled out. Under the illustrative independent model, Var(A−B)=2σ² and a contrast of one Gyr exceeds 1.96√2σ only for σ<0.361 Gyr. With equal correlation ρ, the required scale changes to 1/[1.96√(2−2ρ)]. A common calibration shift cancels from the age difference, so a quoted absolute-age accuracy alone provides no fixed significance. The numerical thresholds are diagnostics for an uncertainty model and are not measured error bars for these populations.

## Reproduce

Run with Python 3.

```python
from math import sqrt
for correlation in (0,0.5,0.9):
    print("correlation:",correlation,"maximum equal standard error (Gyr):",round(1/(1.96*sqrt(2*(1-correlation))),3))
```

Output:

```text
correlation: 0 maximum equal standard error (Gyr): 0.361
correlation: 0.5 maximum equal standard error (Gyr): 0.51
correlation: 0.9 maximum equal standard error (Gyr): 1.141
```

[Globular cluster formation and evolution in the context of cosmological galaxy assembly: open questions](https://doi.org/10.1098/rspa.2017.0616) · [Full source](https://arxiv.org/pdf/1801.05818)

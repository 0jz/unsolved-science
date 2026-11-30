# A charge where the fermion and scalar positivity tests differ

Equation (4.33) tests the ordinary U(1) charge-to-mass ratio z₀₂ of the zero mode after circle compactification. Set t = z₀₂². Table 2 gives (λ₃, λ₄) in units of 1/(3840π) as (7, 4) for scalars and (16, −8) for fermions. Removing that common positive factor gives t(7t + 4) and 8t(2t − 1), respectively. The nonzero fermion boundary is therefore t = 1/2, where the scalar polynomial still equals 15/4 in the same units. For 0 < t < 1/2, only the fermion contribution violates this inequality. Keeping the factor t also preserves the neutral equality case for both spins. This comparison uses the authors’ leading small-radius expression and their choice γ₂ = 0. It tests one positivity condition within that regime, leaving the other consistency conditions open.

## Reproduce

Run with Python 3.

```python
from fractions import Fraction

scalar_quartic, scalar_quadratic = 7, 4
fermion_quartic, fermion_quadratic = 16, -8
t = Fraction(-fermion_quadratic, fermion_quartic)
print('Nonzero fermion boundary, z02 squared:', t)
print('Fermion polynomial in table units:', t * (fermion_quartic * t + fermion_quadratic))
print('Scalar polynomial in table units:', t * (scalar_quartic * t + scalar_quadratic))
```

Output:

```text
Nonzero fermion boundary, z02 squared: 1/2
Fermion polynomial in table units: 0
Scalar polynomial in table units: 15/4
```

[A Tower Weak Gravity Conjecture from Infrared Consistency](https://doi.org/10.1002/prop.201800020) · [Full paper](https://arxiv.org/pdf/1802.04287)

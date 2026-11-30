# Local distance contraction at the backreaction threshold

Table 1 writes the axio-dilaton as S = gₛ⁻¹ − iC₀. In the paper’s subsequent convention S = s + ic, this gives s = gₛ⁻¹ and c = −C₀. Applying the K = −log(s) assumption of equation (2.7) to this pair gives a local proper axion displacement proportional to |dC₀|/s. Equation (2.8) places the onset of substantial backreaction at δs(θc) ≃ s₀. On the branch where s increases, taking equality as the reference point gives s = 2s₀. The axion kinetic metric there is one quarter of its initial value, so an equal coordinate increment contributes half as much proper axion distance. The overall kinetic normalization cancels in this comparison. This quantifies the local change at the paper’s approximate onset criterion. An integrated trajectory length would additionally require the saxion profile along the excursion.

## Reproduce

Run with Python 3.

```python
from fractions import Fraction

# Evaluate the positive-displacement boundary delta_s = s_initial.
delta_s_over_initial = Fraction(1)
s_over_initial = 1 + delta_s_over_initial
axion_length_ratio = 1 / s_over_initial
print('Saxion value / initial value:', s_over_initial)
print('Axion metric / initial metric:', axion_length_ratio ** 2)
print('Proper axion length per coordinate increment / initial value:', axion_length_ratio)
```

Output:

```text
Saxion value / initial value: 2
Axion metric / initial metric: 1/4
Proper axion length per coordinate increment / initial value: 1/2
```

[The swampland conjecture and F-term axion monodromy inflation](https://doi.org/10.1007/jhep07(2017)145) · [Full paper](https://arxiv.org/pdf/1703.05776)

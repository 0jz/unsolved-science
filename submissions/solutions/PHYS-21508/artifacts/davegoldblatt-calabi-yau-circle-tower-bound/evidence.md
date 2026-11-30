# Comparing the two towers in a four-dimensional decompactification limit

For the Type IIA compactification on a Calabi–Yau threefold that is a ℙ¹ fibration over ℙ², the paper identifies two towers along the same decompactification direction, ρ̂ → ∞. With proper radion distance measured in four-dimensional Planck units, κ₄ρ̂, the reported mass exponents are 1/√6 for the Calabi–Yau Kaluza–Klein modes and √(3/2) for the M-theory circle modes, identified as D0-branes in Type IIA. Equation (2.10) gives a threshold of 1/√2 at d = 4. Dividing each squared exponent by the squared threshold gives exactly 1/3 and 3, respectively. Thus the circle tower’s mass falls exponentially faster and supplies a witness for the proposed lightest-tower bound in this direction. The exponents establish the asymptotic ordering. The mass prefactors would also be needed to locate a crossing at finite distance.

## Reproduce

Run with Python 3.

```python
from fractions import Fraction

d = 4
bound_squared = Fraction(1, d - 2)
cy_squared = Fraction(1, 6)
circle_squared = Fraction(3, 2)
print('Four-dimensional bound squared:', bound_squared)
print('Calabi-Yau exponent squared / bound squared:', cy_squared / bound_squared)
print('Circle exponent squared / bound squared:', circle_squared / bound_squared)
```

Output:

```text
Four-dimensional bound squared: 1/2
Calabi-Yau exponent squared / bound squared: 1/3
Circle exponent squared / bound squared: 3
```

[Sharpening the Distance Conjecture in diverse dimensions](https://doi.org/10.1007/jhep12(2022)114) · [Full paper](https://arxiv.org/pdf/2206.04063)

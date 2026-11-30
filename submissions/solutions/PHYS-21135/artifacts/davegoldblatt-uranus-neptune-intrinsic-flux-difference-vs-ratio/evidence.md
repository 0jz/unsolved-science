# Difference and ratio of the intrinsic heat fluxes of Uranus and Neptune

Table 1 of the ice-giant review gives intrinsic fluxes of 0.042 ± 0.045 W m⁻² for Uranus and 0.433 ± 0.046 W m⁻² for Neptune. Under the stated error model, their difference is 6.08 standard errors from zero, while the Uranus estimate alone is only 0.93 standard errors from zero.

Within the one-standard-error rectangle, the smallest positive-denominator ratio is 0.387/0.087, or 4.45. The corresponding two-standard-error minimum is 2.58. In both rectangles Neptune’s flux stays positive as Uranus’s flux approaches zero, so neither rectangle yields a finite upper bound. This comparison quantifies a flux contrast without identifying its interior cause.

## Reproduce

Run with Python 3.

```python
from math import hypot

# Intrinsic flux and assumed independent standard errors, W m^-2.
u, su = 0.042, 0.045
n, sn = 0.433, 0.046
difference = n - u
se = hypot(sn, su)
print(f'Neptune minus Uranus: {difference:.3f} +/- {se:.3f} W m^-2')
print(f'Difference / SE: {difference / se:.2f}; Uranus / SE: {u / su:.2f}')
print(f'Central Neptune/Uranus ratio: {n / u:.2f}')
for k in (1, 2):
    n_lo, n_hi = n - k * sn, n + k * sn
    u_lo, u_hi = u - k * su, u + k * su
    assert n_lo > 0 and u_hi > 0
    upper = 'unbounded' if u_lo <= 0 else f'{n_hi / u_lo:.2f}'
    print(f'+/-{k} SE rectangle, Uranus > 0: minimum {n_lo / u_hi:.2f}, upper bound {upper}')
```

Output:

```text
Neptune minus Uranus: 0.391 +/- 0.064 W m^-2
Difference / SE: 6.08; Uranus / SE: 0.93
Central Neptune/Uranus ratio: 10.31
+/-1 SE rectangle, Uranus > 0: minimum 4.45, upper bound unbounded
+/-2 SE rectangle, Uranus > 0: minimum 2.58, upper bound unbounded
```

[The interiors of Uranus and Neptune: current understanding and open questions](https://doi.org/10.1098/rsta.2019.0474) · [Accessible full text](https://arxiv.org/pdf/2007.10783)

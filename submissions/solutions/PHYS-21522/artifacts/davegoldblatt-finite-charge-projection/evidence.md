# Finite-charge normalization in the two-field Higgsing example

Take canonical, orthogonal kinetic terms and equal ultraviolet couplings g as in the article’s example. The unit massless direction is proportional to (1,−Z). Thus charges (1,0) and (0,1) project to 1/√(1+Z²) and −Z/√(1+Z²), in units of g. The ratio of their absolute couplings is exactly Z, although the smaller coupling equals g/Z only at leading order for large Z. The Higgs charge has zero projection, providing an independent normalization check. This verifies charge bookkeeping in the model, without testing ultraviolet completion.

## Reproduce

Run with Python 3.

```python
from math import hypot
for z in (2,10,100):
    length=hypot(1,z)
    exact=1/length
    print(z,"g_eff/g",round(exact,6),"large-Z relative error",round((1/z)/exact-1,6))
```

Output:

```text
2 g_eff/g 0.447214 large-Z relative error 0.118034
10 g_eff/g 0.099504 large-Z relative error 0.004988
100 g_eff/g 0.01 large-Z relative error 5e-05
```

[Weak gravity conjecture and effective field theory](https://doi.org/10.1103/physrevd.95.025013) · [Full source](https://arxiv.org/pdf/1608.06951)

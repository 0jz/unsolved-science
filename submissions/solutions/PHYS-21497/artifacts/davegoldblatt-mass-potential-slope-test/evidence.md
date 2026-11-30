# An exponential-slope test for the proposed mass–potential correspondence

The article proposes a schematic correspondence m∼|V|¹ᐟ² and quotes four-dimensional lower scales λ≥√(2/3)/2 and c≥√(2/3). At their common limiting values 2λ−c=0. In contrast, take λ=√(2/3) while leaving c=√(2/3). Both lower bounds hold and the ratio m²/|V| decays with field distance. These constructed exponential profiles show why two lower-bound checks cannot establish the proposed correspondence. A fit over a finite distance would also need control of prefactors and subleading variation.

## Reproduce

Run with Python 3.

```python
from math import sqrt,exp
c=sqrt(2/3)
for lam in (c/2,c):
    print("lambda",round(lam,5),"ratio change over unit distance",round(exp(c-2*lam),5))
```

Output:

```text
lambda 0.40825 ratio change over unit distance 1.0
lambda 0.8165 ratio change over unit distance 0.44198
```

[The web of swampland conjectures and the TCC bound](https://doi.org/10.1007/jhep07(2020)162) · [Full source](https://arxiv.org/pdf/2004.00030)

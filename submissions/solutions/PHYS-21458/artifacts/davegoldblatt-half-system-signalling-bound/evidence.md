# Why equation (5.14) gives a negative lower bound for a half-system target

Lashkari and colleagues’ Eq. (5.14) reads t_signal>(8c)⁻¹ log[Dδ/(4|A|)]. In the complete graph D=n−1. For operators of norm at most one the commutator norm is at most two, so a threshold for its magnitude must satisfy δ≤2. If |A|≥n/2, the argument is then bounded above by (n−1)/n. In contrast, fixing |A|=1 and δ=1 makes the logarithm grow with n. These are two different target definitions; the first illustrates the obstruction the authors identify immediately after (5.14).

## Reproduce

Run with Python 3.

```python
from math import log
for n in (16,64,1024):
    print(n,"half-system upper bound for log argument:",(n-1)/n,"single-site log for delta=1:",round(log((n-1)/4),4))
```

Output:

```text
16 half-system upper bound for log argument: 0.9375 single-site log for delta=1: 1.3218
64 half-system upper bound for log argument: 0.984375 single-site log for delta=1: 2.7568
1024 half-system upper bound for log argument: 0.9990234375 single-site log for delta=1: 5.5442
```

[Towards the fast scrambling conjecture](https://doi.org/10.1007/jhep04(2013)022) · [Full source](https://arxiv.org/pdf/1111.6580)

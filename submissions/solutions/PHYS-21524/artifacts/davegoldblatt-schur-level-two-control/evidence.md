# The two level-two Schur terms that can cancel in a β=1 test

The paper’s β=1 construction uses the ordinary Schur basis. Eq. (11) gives χ₂=(p₁²+p₂)/2 and χ₁₁=(p₁²−p₂)/2 with pₖ=Σzᵢᵏ. Choosing z=(1,−1) gives p₁=0,p₂=2; the symmetric and antisymmetric components have opposite signs. Their sum therefore vanishes both for the correct implementation and one that interchanges the two labels. Their difference distinguishes the cases. The example validates a local algebraic ingredient of the computation, not the full AGT identity.

## Reproduce

Run with Python 3.

```python
from fractions import Fraction as F
for z in ((1,-1),(-1,1),(1,2)):
    p1=sum(z);p2=sum(v*v for v in z)
    sym=F(p1*p1+p2,2); antisym=F(p1*p1-p2,2)
    print(z,"partitions (2),(1,1):",sym,antisym,"difference:",sym-antisym)
```

Output:

```text
(1, -1) partitions (2),(1,1): 1 -1 difference: 2
(-1, 1) partitions (2),(1,1): 1 -1 difference: 2
(1, 2) partitions (2),(1,1): 7 2 difference: 5
```

[A direct proof of AGT conjecture at β = 1](https://doi.org/10.1007/jhep02(2011)067) · [Full source](https://arxiv.org/pdf/1012.3137)

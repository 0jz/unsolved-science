# A full two-qubit correlation table shared by both measurement models

Section 3 identifies the two-qubit CHSH scenario as a case where extremal correlations have finite realizations. For an explicit witness, take the state (|00⟩+|11⟩)/√2. Alice measures Z or X, and Bob measures (Z+X)/√2 or (Z−X)/√2, with outcomes ±1. On the joint space, Alice’s A⊗I commutes with Bob’s I⊗B because both product orders equal A⊗B. In setting order 00, 01, 10, 11, the correlators are (1,1,1,−1)/√2, giving CHSH value 2√2. Every local mean is zero, so each correlator E also fixes all four joint probabilities through P(a,b)=(1+abE)/4. This places one complete correlation table in both sets. The construction starts with tensor factors, so it cannot establish that an arbitrary commuting realization on an infinite-dimensional space admits tensor-product approximation. The paper’s Theorem 4.1 proves a conditional statement for every bipartite Bell scenario, with Kirchberg’s QWEP conjecture as its hypothesis. Ji and colleagues subsequently established a negative solution to the general Tsirelson problem in MIP*=RE. The finite example here illustrates the overlap of the sets.

## Reproduce

Run with Python 3.

```python
from math import sqrt

Z = ((1, 0), (0, -1))
X = ((0, 1), (1, 0))
psi = (1/sqrt(2), 0, 0, 1/sqrt(2))
correlations = []
for x, A in enumerate((Z, X)):
    for y, sign in enumerate((1, -1)):
        B = [[(Z[i][j] + sign*X[i][j])/sqrt(2) for j in range(2)] for i in range(2)]
        E = sum(psi[2*i+j]*A[i][k]*B[j][l]*psi[2*k+l] for i in range(2) for j in range(2) for k in range(2) for l in range(2))
        correlations.append(E)
        print(f'settings {x}{y}: E={E:.8f}, P(++ )={(1+E)/4:.8f}, P(+-)={(1-E)/4:.8f}')
print('CHSH =', sum(correlations[:3]) - correlations[3])
```

Output:

```text
settings 00: E=0.70710678, P(++ )=0.42677670, P(+-)=0.07322330
settings 01: E=0.70710678, P(++ )=0.42677670, P(+-)=0.07322330
settings 10: E=0.70710678, P(++ )=0.42677670, P(+-)=0.07322330
settings 11: E=-0.70710678, P(++ )=0.07322330, P(+-)=0.42677670
CHSH = 2.8284271247461894
```

[TSIRELSON'S PROBLEM AND KIRCHBERG'S CONJECTURE](https://doi.org/10.1142/s0129055x12500122) · [Ji et al., MIP*=RE](https://arxiv.org/abs/2001.04383) · [Full paper](https://arxiv.org/pdf/1008.1168)

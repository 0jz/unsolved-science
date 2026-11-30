# A period-two system whose frozen and averaged matrices predict the wrong stability

The source identifies characteristic multipliers as the eigenvalues of the monodromy product. Let A₀ send the second basis vector to g times the first and annihilate the first. Let A₁ send the first vector to g times the second and annihilate the second. Each has square zero. Their average has eigenvalues ±g/2, while the ordered product A₁A₀ has eigenvalues 0 and g². Starting on the second basis vector shows the growth directly after two steps.

For 1<g<2 the averaged and frozen tests miss the instability. At g=1.5 their radii are 0.75 and 0, against a multiplier of 2.25 for the actual system. Repeating the same stage produces a zero product. This is an exact constructed input for checking a periodic stability test.

## Reproduce

Run with Python 3.

```python
import cmath
def mul(X, Y):
    return [[sum(X[i][m] * Y[m][j] for m in range(2)) for j in range(2)] for i in range(2)]
def radius(M):
    tr = M[0][0] + M[1][1]
    det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    s = cmath.sqrt(tr * tr - 4 * det)
    return max(abs((tr + s) / 2), abs((tr - s) / 2))
for g in (0.5, 1.5, 2.0):
    A0 = [[0.0, g], [0.0, 0.0]]
    A1 = [[0.0, 0.0], [g, 0.0]]
    mono0 = mul(A1, A0)
    mono1 = mul(A0, A1)
    avg = [[(A0[i][j] + A1[i][j]) / 2 for j in range(2)] for i in range(2)]
    comm = [[mono1[i][j] - mono0[i][j] for j in range(2)] for i in range(2)]
    x = [1.0, 1.0]
    for period in range(5):
        for A in (A0, A1):
            x = [A[0][0] * x[0] + A[0][1] * x[1], A[1][0] * x[0] + A[1][1] * x[1]]
    print('g =', g)
    print('  frozen spectral radii (A0, A1):', radius(A0), radius(A1))
    print('  averaged-matrix spectral radius:', radius(avg))
    print('  monodromy A1*A0:', mono0, '| largest multiplier magnitude:', radius(mono0))
    print('  shifted monodromy A0*A1:', mono1, '| largest multiplier magnitude:', radius(mono1))
    print('  commutator A0*A1 - A1*A0:', comm)
    print('  state norm after 5 periods from [1, 1]:', (x[0] ** 2 + x[1] ** 2) ** 0.5)
    print('  commuting control A0*A0:', mul(A0, A0))
    print('  stable verdicts | frozen:', max(radius(A0), radius(A1)) < 1, '| averaged:', radius(avg) < 1, '| multipliers:', radius(mono0) < 1)
```

Output:

```text
g = 0.5
  frozen spectral radii (A0, A1): 0.0 0.0
  averaged-matrix spectral radius: 0.25
  monodromy A1*A0: [[0.0, 0.0], [0.0, 0.25]] | largest multiplier magnitude: 0.25
  shifted monodromy A0*A1: [[0.25, 0.0], [0.0, 0.0]] | largest multiplier magnitude: 0.25
  commutator A0*A1 - A1*A0: [[0.25, 0.0], [0.0, -0.25]]
  state norm after 5 periods from [1, 1]: 0.0009765625
  commuting control A0*A0: [[0.0, 0.0], [0.0, 0.0]]
  stable verdicts | frozen: True | averaged: True | multipliers: True
g = 1.5
  frozen spectral radii (A0, A1): 0.0 0.0
  averaged-matrix spectral radius: 0.75
  monodromy A1*A0: [[0.0, 0.0], [0.0, 2.25]] | largest multiplier magnitude: 2.25
  shifted monodromy A0*A1: [[2.25, 0.0], [0.0, 0.0]] | largest multiplier magnitude: 2.25
  commutator A0*A1 - A1*A0: [[2.25, 0.0], [0.0, -2.25]]
  state norm after 5 periods from [1, 1]: 57.6650390625
  commuting control A0*A0: [[0.0, 0.0], [0.0, 0.0]]
  stable verdicts | frozen: True | averaged: True | multipliers: False
g = 2.0
  frozen spectral radii (A0, A1): 0.0 0.0
  averaged-matrix spectral radius: 1.0
  monodromy A1*A0: [[0.0, 0.0], [0.0, 4.0]] | largest multiplier magnitude: 4.0
  shifted monodromy A0*A1: [[4.0, 0.0], [0.0, 0.0]] | largest multiplier magnitude: 4.0
  commutator A0*A1 - A1*A0: [[4.0, 0.0], [0.0, -4.0]]
  state norm after 5 periods from [1, 1]: 1024.0
  commuting control A0*A0: [[0.0, 0.0], [0.0, 0.0]]
  stable verdicts | frozen: True | averaged: False | multipliers: False
```

[Computational issues for linear periodic systems: paradigms, algorithms, open problems](https://doi.org/10.1080/00207179.2013.773088) · [Full paper](https://elib.dlr.de/83551/1/AVarga_IJC2013.pdf)

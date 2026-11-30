# A normalized two-site density has a directional derivative that a particle-adding direction lacks

For a one-particle hopping Hamiltonian of unit amplitude, the constrained kinetic functional on n₁+n₂=1 is −2√(n₁n₂); take it as +∞ outside the simplex. For potential (0,1) the minimizing density is approximately (0.7236,0.2764). Along (1,−1) the derivative is 1, as predicted by the negative potential pairing. Along (1,0), each positive step leaves the domain. No finite derivative on both directions exists.

The notes distinguish a full-space Gâteaux derivative from number-conserving variations. In this elementary example the subgradient inequality is invariant under adding c(1,1) because density differences have sum zero. The grid is a numerical check on that analytical identity. The example leaves the continuum representability questions open.

## Reproduce

Run with Python 3.

```python
import math

HOP = 1.0  # hopping of the two-site analogue (synthetic choice)

def ground_density(v1, v2):
    d = v2 - v1
    r = math.sqrt(d * d + 4 * HOP * HOP)
    n1 = 0.5 * (1 + d / r)
    return n1, 1 - n1, 0.5 * (v1 + v2) - 0.5 * r

def t_lieb(n1, n2):
    # constrained-search kinetic functional; +inf off the one-particle simplex
    if n1 < 0 or n2 < 0 or abs(n1 + n2 - 1) > 1e-12:
        return math.inf
    return -2 * HOP * math.sqrt(n1 * n2)

v1, v2 = 0.0, 1.0  # synthetic potential
n1, n2, e0 = ground_density(v1, v2)
t0 = t_lieb(n1, n2)
print('density for v = (0, 1):', round(n1, 6), round(n2, 6))
print('T[n]:', round(t0, 6), '| T[n] + <v,n>:', round(t0 + v1 * n1 + v2 * n2, 6), '| exact ground energy:', round(e0, 6))

print('-- number-conserving directions (finite, linear) --')
for h in ((1, -1), (-1, 1)):
    target = -(v1 * h[0] + v2 * h[1])
    for eps in (1e-3, 1e-5, 1e-7):
        q = (t_lieb(n1 + eps * h[0], n2 + eps * h[1]) - t0) / eps
        print('h =', h, '| eps =', eps, '| quotient =', round(q, 6), '| -<v,h> =', target)

print('-- number-changing directions (leave the domain) --')
for h in ((1, 0), (1, 1)):
    q = (t_lieb(n1 + 1e-5 * h[0], n2 + 1e-5 * h[1]) - t0) / 1e-5
    print('h =', h, '| quotient =', q)

def min_gap(g1, g2):
    best = math.inf
    for k in range(1001):
        m1 = k / 1000.0
        m2 = 1.0 - m1
        gap = t_lieb(m1, m2) - t0 - (g1 * (m1 - n1) + g2 * (m2 - n2))
        best = min(best, gap)
    return best

print('-- subgradient inequality T[m] >= T[n] + <g, m - n> on a 1001-point grid --')
for c in (-3.0, 0.0, 2.5):
    gap = min_gap(-v1 + c, -v2 + c)
    print('g = -v + c*(1,1), c =', c, '| min gap =', gap, '| holds:', gap >= -1e-12)
bad = min_gap(0.0, -2.0)
print('control g = -(0, 2) from a different potential | min gap =', round(bad, 6), '| violated:', bad < 0)

print('-- boundary case n -> (0, 1) --')
for x in (1e-2, 1e-4, 1e-6):
    slope = -HOP * (1 - 2 * x) / math.sqrt(x * (1 - x))
    print('n1 =', x, '| dT/dn1 = required v2 - v1 =', round(slope, 3))
print('T at n = (0, 1):', t_lieb(0.0, 1.0) + 0.0, '(finite, but no finite slope)')
print('site-1 density for v = (1e6, 0), still positive:', ground_density(1e6, 0.0)[0])
```

Output:

```text
density for v = (0, 1): 0.723607 0.276393
T[n]: -0.894427 | T[n] + <v,n>: -0.618034 | exact ground energy: -0.618034
-- number-conserving directions (finite, linear) --
h = (1, -1) | eps = 0.001 | quotient = 1.002798 | -<v,h> = 1.0
h = (1, -1) | eps = 1e-05 | quotient = 1.000028 | -<v,h> = 1.0
h = (1, -1) | eps = 1e-07 | quotient = 1.0 | -<v,h> = 1.0
h = (-1, 1) | eps = 0.001 | quotient = -0.997208 | -<v,h> = -1.0
h = (-1, 1) | eps = 1e-05 | quotient = -0.999972 | -<v,h> = -1.0
h = (-1, 1) | eps = 1e-07 | quotient = -1.0 | -<v,h> = -1.0
-- number-changing directions (leave the domain) --
h = (1, 0) | quotient = inf
h = (1, 1) | quotient = inf
-- subgradient inequality T[m] >= T[n] + <g, m - n> on a 1001-point grid --
g = -v + c*(1,1), c = -3.0 | min gap = 4.323326874278166e-07 | holds: True
g = -v + c*(1,1), c = 0.0 | min gap = 4.323326874278166e-07 | holds: True
g = -v + c*(1,1), c = 2.5 | min gap = 4.323326874278166e-07 | holds: True
control g = -(0, 2) from a different potential | min gap = -0.072572 | violated: True
-- boundary case n -> (0, 1) --
n1 = 0.01 | dT/dn1 = required v2 - v1 = -9.849
n1 = 0.0001 | dT/dn1 = required v2 - v1 = -99.985
n1 = 1e-06 | dT/dn1 = required v2 - v1 = -999.998
T at n = (0, 1): 0.0 (finite, but no finite slope)
site-1 density for v = (1e6, 0), still positive: 1.0000333894311098e-12
```

[Notes on open questions within density functional theory (existence of a derivative of the Lieb functional in a restricted sense and non-interacting $v$-representability)](https://doi.org/10.48550/arxiv.2102.03637) · [Full paper](https://arxiv.org/pdf/2102.03637)

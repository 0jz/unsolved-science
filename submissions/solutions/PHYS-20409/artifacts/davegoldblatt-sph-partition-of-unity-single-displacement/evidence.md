# Displacing one SPH particle preserves total pair balance while breaking a local constant-field test

The SPHERIC review identifies failure of the particle-volume partition and of the conservative constant-field gradient as related numerical problems. Use an equal-volume one-dimensional lattice, a compact cubic B-spline kernel and smoothing length equal to the spacing. On the regular lattice the kernel weights add to one and the gradient of a constant vanishes. Moving a single particle by one quarter of the spacing gives neighboring kernel sums 147/128 and 347/384.

For the symmetric pair formula the four affected gradients still sum to zero, exactly, although all four differ from zero. This example retains global pair balance at the same time that it fails the local constant-field test. It evaluates a specified stencil and displacement, without estimating errors on an empirical flow.

## Reproduce

Run with Python 3.

```python
from fractions import Fraction as F

def B(q):
  a = abs(q)
  if a < 1:
    return F(2, 3) - a * a + a ** 3 / 2
  if a < 2:
    return (2 - a) ** 3 / 6
  return F(0)

def dB(q):
  a = abs(q)
  s = (q > 0) - (q < 0)
  if a < 1:
    return s * (-2 * a + F(3, 2) * a * a)
  if a < 2:
    return -s * (2 - a) ** 2 / 2
  return F(0)

def run(dx, eps, n=6):
  h = dx
  xs = {j: (eps * dx if j == 0 else j * dx) for j in range(-n, n + 1)}
  out = {}
  for i, xi in xs.items():
    s0 = sum(dx * B((xi - xj) / h) / h for xj in xs.values())
    gcons = sum(dx * (1 + 1) * dB((xi - xj) / h) / (h * h) for xj in xs.values())
    gdiff = sum(dx * (1 - 1) * dB((xi - xj) / h) / (h * h) for xj in xs.values())
    shep = sum(dx * B((xi - xj) / h) / h * 1 for xj in xs.values()) / s0
    out[i] = (s0, gcons, gdiff, shep)
  return out

one = F(1)
u = run(one, F(0))
print('uniform lattice, h = dx: max |kernel sum - 1| =', max(abs(u[i][0] - 1) for i in range(-3, 4)))
print('uniform lattice: max |conservative gradient of f = 1| =', max(abs(u[i][1]) for i in range(-3, 4)))
d = run(one, F(1, 4))
for i in range(-2, 4):
  s0, gc, gd, sh = d[i]
  print('particle', i, '| kernel sum =', s0, '=', round(float(s0), 4), '| conservative grad =', gc, '| difference grad =', gd, '| Shepard value =', sh)
print('momentum checksum sum_i V_i * conservative grad_i over all particles =', sum(one * v[1] for v in d.values()))
for dx in (F(1), F(1, 2), F(1, 4)):
  r = run(dx, F(1, 4))
  print('dx =', dx, '| kernel-sum error at particle 1 =', r[1][0] - 1, '| conservative grad at particle 1 =', r[1][1])
```

Output:

```text
uniform lattice, h = dx: max |kernel sum - 1| = 0
uniform lattice: max |conservative gradient of f = 1| = 0
particle -2 | kernel sum = 1 = 1.0 | conservative grad = 0 | difference grad = 0 | Shepard value = 1
particle -1 | kernel sum = 347/384 = 0.9036 | conservative grad = -7/16 | difference grad = 0 | Shepard value = 1
particle 0 | kernel sum = 135/128 = 1.0547 | conservative grad = 13/16 | difference grad = 0 | Shepard value = 1
particle 1 | kernel sum = 147/128 = 1.1484 | conservative grad = -5/16 | difference grad = 0 | Shepard value = 1
particle 2 | kernel sum = 385/384 = 1.0026 | conservative grad = -1/16 | difference grad = 0 | Shepard value = 1
particle 3 | kernel sum = 1 = 1.0 | conservative grad = 0 | difference grad = 0 | Shepard value = 1
momentum checksum sum_i V_i * conservative grad_i over all particles = 0
dx = 1 | kernel-sum error at particle 1 = 19/128 | conservative grad at particle 1 = -5/16
dx = 1/2 | kernel-sum error at particle 1 = 19/128 | conservative grad at particle 1 = -5/8
dx = 1/4 | kernel-sum error at particle 1 = 19/128 | conservative grad at particle 1 = -5/4
```

[Grand challenges for Smoothed Particle Hydrodynamics numerical schemes](https://doi.org/10.1007/s40571-020-00354-1) · [Full paper](https://link.springer.com/content/pdf/10.1007/s40571-020-00354-1.pdf)

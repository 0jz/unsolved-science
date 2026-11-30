# Radius sensitivity of two definitions of interfacial tension

Equations (18), (20) and (54) show that, with the pressure difference fixed by quantities independent of the dividing surface, the total-differential tension is proportional to the chosen radius (Eq. 54). They add that the test-area method has no clearly defined radius, uses the equimolar radius by convention, and returns a larger tension when a smaller radius is chosen. The benchmark quantifies that contrast through the geometry of the test deformation, which is why the sphere's second-order area response matters for this source in particular.

Since the area change equals (2/5) chi squared times the sphere area, a tension formed as free-energy change over area change scales as the inverse square of the assumed radius, provided the free-energy change does not depend on the convention. No simulation result is reproduced, and nothing is concluded about which definition has thermodynamic meaning, which the source itself leaves open.

## Reproduce

Run with Python 3.

```python
import math

def sphere_area_ratio(chi):
    # unit sphere under Eq. (18) as given in the proposal: semi-axes a = b = sqrt(1+chi), c = 1/(1+chi)
    a = math.sqrt(1 + chi)
    c = 1 / (1 + chi)
    if a > c:   # oblate spheroid
        e = math.sqrt(1 - c * c / (a * a))
        area = 2 * math.pi * a * a + math.pi * c * c / e * math.log((1 + e) / (1 - e))
    else:       # prolate spheroid
        e = math.sqrt(1 - a * a / (c * c))
        area = 2 * math.pi * a * a + 2 * math.pi * a * c * math.asin(e) / e
    return area / (4 * math.pi)

for chi in (0.1, -0.1, 0.01, -0.01, 0.001, -0.001):
    d = sphere_area_ratio(chi) - 1
    planar = math.sqrt(1 + chi) ** 2 - 1
    print('chi=%+.3f  sphere dA/A=%.4e  dA/A/chi^2=%.4f  planar dA/A=%+.4f'
          % (chi, d, d / chi ** 2, planar))

print('small-chi coefficient expected from l=2 shape mode: %.4f' % (2 / 5))
print('volume factor of Eq. (18) at chi=0.1: %.6f' % (math.sqrt(1.1) ** 2 / 1.1))

s = 0.99  # probe: radius convention 1 % smaller
print('test-area gamma factor for radius x0.99 (scales as R^-2, derived): %.4f' % s ** -2)
print('Eq. (54) gamma factor for radius x0.99 (scales as R^+1): %.4f' % s)
```

Output:

```text
chi=+0.100  sphere dA/A=3.7172e-03  dA/A/chi^2=0.3717  planar dA/A=+0.1000
chi=-0.100  sphere dA/A=4.3307e-03  dA/A/chi^2=0.4331  planar dA/A=-0.1000
chi=+0.010  sphere dA/A=3.9698e-05  dA/A/chi^2=0.3970  planar dA/A=+0.0100
chi=-0.010  sphere dA/A=4.0307e-05  dA/A/chi^2=0.4031  planar dA/A=-0.0100
chi=+0.001  sphere dA/A=3.9970e-07  dA/A/chi^2=0.3997  planar dA/A=+0.0010
chi=-0.001  sphere dA/A=4.0031e-07  dA/A/chi^2=0.4003  planar dA/A=-0.0010
small-chi coefficient expected from l=2 shape mode: 0.4000
volume factor of Eq. (18) at chi=0.1: 1.000000
test-area gamma factor for radius x0.99 (scales as R^-2, derived): 1.0203
Eq. (54) gamma factor for radius x0.99 (scales as R^+1): 0.9900
```

[Open questions on defining and computing the vapour-liquid surface tension by virial and test transformation approaches](https://doi.org/10.48550/arxiv.2501.12755) · [Accessible full text](https://arxiv.org/pdf/2501.12755)

# Four exact force samples leave a nonzero closed-loop work undetected

Table 1 defines strong, physics-embedded learning by the constraint encoded in the architecture. The accompanying text names energy conservation in machine-learning interatomic potentials. A synthetic check asks whether agreement on sampled forces suffices to accept a predictor as conservative. In two dimensionless displacement coordinates, use the energy U=(x²+y²)/2, whose force is (−x,−y). Give a second predictor the additional vertical force xy(1−y). Both match the energy-derived force exactly at all four corners of the unit square. Around its counterclockwise boundary, the added force does work only on the right edge, where its integral is ∫₀¹ y(1−y)dy=1/6. The energy-derived predictor gives zero net work. One loop therefore rules out a scalar potential for the second predictor despite identical corner errors. The benchmark tests the review’s architectural distinction. Its coordinates and forces are constructed, and it supplies no accuracy estimate for a fitted material model.

## Reproduce

Run with Python 3.

```python
from fractions import Fraction as F

corners = [(0, 0), (1, 0), (1, 1), (0, 1)]
def force(x, y, extra):
    return -x, -y + extra*x*y*(1-y)

for extra, label in ((0, 'energy-derived'), (1, 'unconstrained')):
    error = max(abs(p-q) for x, y in corners for p, q in zip(force(x,y,extra), force(x,y,0)))
    work = F(0)
    for (x,y), (u,v) in zip(corners, corners[1:] + corners[:1]):
        dx, dy = u-x, v-y
        # Simpson integration is exact for the quadratic force along each edge.
        for t, weight in ((0,1), (F(1,2),4), (1,1)):
            fx, fy = force(x+t*dx, y+t*dy, extra)
            work += F(weight,6)*(fx*dx + fy*dy)
    print(f'{label}: maximum corner component error={error}, closed-loop work={work}')
```

Output:

```text
energy-derived: maximum corner component error=0, closed-loop work=0
unconstrained: maximum corner component error=0, closed-loop work=1/6
```

[Physics-Integrated Machine Learning for Materials Science — Conceptual Taxonomies and Open Questions](https://doi.org/10.68159/p970931732) · [Full paper](https://iamrp.net/storage/pub-article-files/article-p970931732.pdf?ts=1788793233)

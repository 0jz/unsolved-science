# Where the Sun falls between the two reported stellar cycle branches

Thompson’s solar and stellar review gives approximate stellar branches at 90 and 400 rotations per activity cycle, then cites 11 years and 26 days for the Sun. On a logarithmic scale the boundary equidistant from the two branches is √(90×400)≈190 rotations. The reported activity period places the Sun on the 90 side of that boundary. Substituting the full magnetic return period moves it to the 400 side. This change in the nearer branch is solely a change in the observable used to define a cycle and does not establish membership in either stellar population.

## Reproduce

Run with Python 3.

```python
from math import sqrt
print("equal logarithmic distance:",sqrt(90*400))
for years in (11,22):
    print(years,"years gives",round(years*365.25/26,2),"rotations")
```

Output:

```text
equal logarithmic distance: 189.73665961010275
11 years gives 154.53 rotations
22 years gives 309.06 rotations
```

[Grand challenges in the physics of the sun and sun-like stars](https://doi.org/10.3389/fspas.2014.00001) · [Full source](https://www.frontiersin.org/articles/10.3389/fspas.2014.00001/pdf)

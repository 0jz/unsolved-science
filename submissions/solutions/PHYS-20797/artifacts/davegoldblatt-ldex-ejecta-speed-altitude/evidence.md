# Checking the launch-speed scale attached to the lunar dust-cloud fit

The Nature report’s figure identifies the high-speed fitting range as u≥400 m/s and gives h≈50 km for scale. With lunar gravity 1.62 m/s² the constant-gravity vertical ballistic relation u²/(2g) gives 49.4 km. At an elevation of 45° the vertical speed is smaller by √2 and the height halves. The illustrative oblique trajectory concerns conversion of an individual speed, not the angular distribution of real impacts. Lunar gravity falls with altitude and a more accurate trajectory uses the lunar potential. The check does not assign the Apollo horizon glow to this population.

## Reproduce

Run with Python 3.

```python
from math import radians,sin
for angle in (90,45):
    h=(400*sin(radians(angle)))**2/(2*1.62)
    print(angle,"degrees, maximum altitude (km):",round(h/1000,2))
```

Output:

```text
90 degrees, maximum altitude (km): 49.38
45 degrees, maximum altitude (km): 24.69
```

[Lunar dust and dusty plasmas: Recent developments, advances, and unsolved problems](https://doi.org/10.1016/j.pss.2018.02.010) · [Horányi et al., LDEX observations and speed fit](https://www.nature.com/articles/nature14479)

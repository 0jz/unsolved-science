# What the Asteroid Data Hunter result measured

In its 2015 release NASA specifies the main belt between Mars and Jupiter as the image-analysis population and reports a 15% increase in positive identifications of new asteroids. For a common labelled image set with baseline sensitivity 0.40, a 15% relative gain would raise sensitivity to 0.46. With baseline 0.80 the same relative improvement gives 0.92. The absolute gains differ, even before the switch in orbital population. These numbers illustrate the distinction and do not reconstruct NASA’s undisclosed baseline.

The example also explains why an asteroid-image detection result cannot alone quantify completeness of a survey of near-Earth orbits: that requires orbit classification and an appropriate survey selection function.

## Reproduce

Run with Python 3.

```python
for base in (0.40,0.80):
    new=1.15*base
    print("baseline",base,"updated",round(new,2),"percentage-point gain",round(100*(new-base),1))
```

Output:

```text
baseline 0.4 updated 0.46 percentage-point gain 6.0
baseline 0.8 updated 0.92 percentage-point gain 12.0
```

[NASA's Asteroid Grand Challenge: Strategy, Results, and Lessons Learned](https://doi.org/10.1016/j.spacepol.2018.02.003) · [NASA JPL, Asteroid Data Hunter results from main-belt images](https://www.jpl.nasa.gov/news/new-desktop-application-has-potential-to-increase-asteroid-detection-now-available-to-public/) · [Full source](https://arxiv.org/pdf/1803.04564)

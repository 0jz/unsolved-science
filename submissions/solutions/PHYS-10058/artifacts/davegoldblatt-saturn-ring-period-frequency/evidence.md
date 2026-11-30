# Converting the asymmetric Saturn ring-seismology interval into a frequency interval

Saturn’s normal modes excite waves at resonances in the rings. Mankovich’s account of the ring-seismology result gives a period of 10:33:38 with bounds of −1:19 and +1:52. The central period is 38,018 seconds, so the bounds are 37,939 and 38,130 seconds. In ordinary frequency the slow end comes from the longest period. The calculation converts the published estimate and uncertainty without equating a magnetospheric radio modulation to the rotation rate of the modeled interior.

## Reproduce

Run with Python 3.

```python
t=10*3600+33*60+38
f=1e6/t
print("period seconds:",t-79,t,t+112)
print("frequency, microhertz:",[round(1e6/u,5) for u in (t+112,t,t-79)])
print("frequency offsets:",round(1e6/(t+112)-f,5),round(1e6/(t-79)-f,5))
```

Output:

```text
period seconds: 37939 38018 38130
frequency, microhertz: [26.22607, 26.30333, 26.3581]
frequency offsets: -0.07726 0.05477
```

[Rotation rate of Saturn](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_physics#Astronomy_and_astrophysics) · [Mankovich, Saturn’s rings as a seismograph](https://agupubs.onlinelibrary.wiley.com/doi/full/10.1029/2019AV000142) · [Cassini team report](https://www.jpl.nasa.gov/news/scientists-finally-know-what-time-it-is-on-saturn/)

# Checking the angular size and capture margin of the GSAOI guide window

The on-sky infrared tip-tilt report describes a 4080×4080-pixel GSAOI mosaic with 20 mas pixels and guide windows read on individual detectors. The largest window is 128×128 pixels, reported as about 2.5 arcseconds on a side. This yields 2.56 arcseconds from the stated scale. A star displaced by 1.4 arcseconds along a detector axis could therefore be outside a centered window even though the displacement is less than 2.5 arcseconds. The report’s procedure of checking the full frame when a star fails to appear directly addresses this acquisition problem. Pixel centering and PSF truncation affect the usable margin.

## Reproduce

Run with Python 3.

```python
side=128*20/1000
print("window side (arcsec):",side,"geometric half-width:",side/2)
```

Output:

```text
window side (arcsec): 2.56 geometric half-width: 1.28
```

[Infrared tip-tilt sensing: on-sky experience, lessons learned and unsolved problems](https://doi.org/10.48550/arxiv.2201.05747) · [Full source](https://arxiv.org/pdf/2201.05747)

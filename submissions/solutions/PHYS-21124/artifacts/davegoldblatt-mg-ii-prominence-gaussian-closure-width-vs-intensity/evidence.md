# Characteristic widths and integrated areas in the prominence Mg II h and k profiles

Table 1 compares characteristic IRIS widths of 0.15 Å for h and 0.16 Å for k with 0.40 Å for each static-slab model line. The observed central-intensity ranges lie inside the respective model ranges. The authors also report a 0.40 Å width from a single Gaussian fitted across multiple observed peaks, making the choice of profile component material to the width comparison.

For the k line at 2796.4 Å, the synthetic Gaussian benchmark converts wavelength width to frequency width because the central intensity is per hertz. At a peak of 3.1 × 10⁻⁷ erg s⁻¹ cm⁻² sr⁻¹ Hz⁻¹, a Gaussian would need a width of about 0.29 Å to reach the upper integrated intensity. This is a conditional width inferred from table entries whose pixel-by-pixel pairing is unspecified.

## Reproduce

Run with Python 3.

```python
from math import log, pi, sqrt

# Widths in angstroms. Central intensities in units of 10^-7 per Hz
# and integrated intensities in units of 10^4, both in erg s^-1 cm^-2 sr^-1.
rows = [
    ('h', 0.15, 0.40, (2.0, 2.4), (1.0, 4.0), (1.2, 2.6), 2.4),
    ('k', 0.16, 0.40, (2.3, 3.1), (1.0, 4.3), (1.8, 3.7), 3.7),
]
for line, width, model_width, central, model_central, area, model_area in rows:
    inside = model_central[0] <= central[0] <= central[1] <= model_central[1]
    print(line, 'model/IRIS width', round(model_width / width, 2),
          'central range contained', inside, 'model area in range', area[0] <= model_area <= area[1])
    if line == 'k':
        c = 2.99792458e18  # angstroms per second
        width_hz = c * width / 2796.4**2  # narrow-line approximation
        gaussian = sqrt(pi / (4 * log(2))) * central[1] * 1e-7 * width_hz
        print(f'Synthetic k Gaussian area: {gaussian / 1e4:.2f} x 10^4 erg s^-1 cm^-2 sr^-1')
        print(f'Width required at that peak: {width * area[1] * 1e4 / gaussian:.2f} angstrom')
```

Output:

```text
h model/IRIS width 2.67 central range contained True model area in range True
k model/IRIS width 2.5 central range contained True model area in range True
Synthetic k Gaussian area: 2.02 x 10^4 erg s^-1 cm^-2 sr^-1
Width required at that peak: 0.29 angstrom
```

[Open questions on prominences from coordinated observations by IRIS, Hinode, SDO/AIA, THEMIS, and the Meudon/MSDP](https://doi.org/10.1051/0004-6361/201423922) · [Accessible full text](https://arxiv.org/pdf/1407.3171)

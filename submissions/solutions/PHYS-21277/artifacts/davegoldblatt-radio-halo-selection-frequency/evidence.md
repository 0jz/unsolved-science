# How spectral slope alters the high-frequency visibility of a halo

The cluster radio review uses S∝ν⁻ᵅ, reports indices reaching about 2, and describes observations at 325 MHz and monochromatic powers at 1.4 GHz. Applying this convention to two hypothetical halos normalized to equal 325 MHz flux gives high-frequency fractions (1400/325)⁻¹ and (1400/325)⁻². Equivalently, the latter needs 4.31 times the reference-band flux to clear the same high-frequency threshold. This is a flux-selection calculation; source size, lost interferometric flux, spectral curvature and noise per beam can further alter catalogue completeness.

## Reproduce

Run with Python 3.

```python
ratio=1400/325
for index in (1,2):
    print(index,"high/low flux:",round(ratio**(-index),4),"required low flux per unit high threshold:",round(ratio**index,3))
```

Output:

```text
1 high/low flux: 0.2321 required low flux per unit high threshold: 4.308
2 high/low flux: 0.0539 required low flux per unit high threshold: 18.556
```

[Observational properties of diffuse radio sources in Galaxy Clusters. Current knowledge and open questions](https://doi.org/10.48550/arxiv.1102.1572) · [Full source](https://arxiv.org/pdf/1102.1572)

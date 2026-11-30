# What cross-standard subtraction implies for glass heat-transfer coefficients

The review defines combined surface coefficients as the sum of a convective and a radiative part. It quotes EN ISO 6946 surface resistances with their reciprocal totals, and notes that the glass-specific standard gives the external total of 25 without separating the two contributions. It separately quotes season-specific convective coefficients from ISO 15099. That stated gap makes the size of the non-convective share a source-specific question, answerable by subtraction from quoted numbers.

The horizontal interior resistance of 0.13 m² K/W implies a total of 7.69 W/(m² K). Subtracting the winter convective value of 3.6 leaves 4.09. Outdoors, the total of 25 minus 20 leaves 5.00. These values depend on the compatibility of the standards’ reference conditions. Seasonal comparisons additionally require a radiative term for each season.

## Reproduce

Run with Python 3.

```python
# Units: h in W/(m^2 K), R in m^2 K/W (superscript 2 restored from extracted 'm2')
R = {'inner, upward': 0.10, 'inner, horizontal': 0.13, 'inner, downward': 0.17, 'outer': 0.04}  # EN ISO 6946 as quoted
for k, r in R.items():
    print('%-18s R = %.2f -> h = 1/R = %.2f' % (k, r, 1 / r))
hi_tot = 1 / R['inner, horizontal']
he_tot = 1 / R['outer']
HIC_W, HEC_W = 3.6, 20.0  # ISO 15099 winter convective, as quoted
HIC_S, HEC_S = 2.5, 8.0   # ISO 15099 summer convective, as quoted
ri = hi_tot - HIC_W  # cross-standard construct: total minus convective
re = he_tot - HEC_W
print('implied remainder: internal %.2f (%.0f%% of total), external %.2f (%.0f%% of total)' % (ri, 100 * ri / hi_tot, re, 100 * re / he_tot))
print('pairing sensitivity: internal remainder %.2f if 0.13 is paired with hi;c = 2.5 instead' % (hi_tot - HIC_S))
print('total/convective: internal %.2f, external %.2f' % (hi_tot / HIC_W, he_tot / HEC_W))
```

Output:

```text
inner, upward      R = 0.10 -> h = 1/R = 10.00
inner, horizontal  R = 0.13 -> h = 1/R = 7.69
inner, downward    R = 0.17 -> h = 1/R = 5.88
outer              R = 0.04 -> h = 1/R = 25.00
implied remainder: internal 4.09 (53% of total), external 5.00 (20% of total)
pairing sensitivity: internal remainder 5.19 if 0.13 is paired with hi;c = 2.5 instead
total/convective: internal 2.14, external 1.25
```

[Architectural Glass under Climatic Actions and Fire: Review of State of the Art, Open Problems and Future Perspectives](https://doi.org/10.3390/buildings13040939) · [Accessible full text](https://arts.units.it/bitstream/11368/3044918/1/buildings-13-00939-v5.pdf)

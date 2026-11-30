# Checking the logarithmic scale of primordial abundances

The source table lists standard Big Bang model number ratios relative to hydrogen, on a logarithmic scale where hydrogen is 12, beside cited observations for four isotopes. Recomputing the logarithm reproduces every tabulated value within rounding, so the four comparison rows are read correctly and the lithium offset of about 0.5 dex stated in the review is recovered from its own table.

Because the model column carries no error, an offset expressed in observational errors is not a significance. The synthetic threshold shows the asymmetry without that assumption: a model uncertainty of about 1.5 percent would bring helium-4 to two combined sigma, whereas lithium would need about a factor of 1.7. This is why the source's wording of good agreement for helium and a discrepancy for lithium is compatible with the table. The thresholds are derived bounds, not measured or cited uncertainties.

## Reproduce

Run with Python 3.

```python
import math
# (label, mantissa, exponent, tabulated log eps); exponents re-attached from the line above each row
T = [('D', 2.59, -5, 7.41), ('4He', 8.23, -2, 10.92), ('3He', 1.04, -5, 7.02),
     ('7Li', 5.24, -10, 2.72), ('6Li', 1.23, -14, -1.91), ('9Be', 9.60, -19, -6.02),
     ('10B', 3.00, -21, -8.52), ('11B', 3.05, -16, -3.52), ('12C', 5.34, -16, -3.27),
     ('13C', 1.41, -16, -3.85), ('14C', 1.62, -21, -8.79), ('14N', 6.76, -17, -4.17),
     ('N (isotope label lost)', 2.25, -20, -7.65), ('16O', 9.13, -20, -7.04),
     ('CNO', 7.43, -16, -3.13)]
OBS = {'D': (7.403, 0.007), '4He': (10.932, 0.005), '3He': (7.04, 0.08), '7Li': (2.2, 0.1)}

def le(m, e):
    return 12.0 + math.log10(m) + e

worst = max(abs(le(m, e) - t) for _, m, e, t in T)
print('max |recomputed - tabulated| over 15 rows = %.4f dex (two-decimal rounding allows 0.005)' % worst)

def need(gap, s, z):
    # SYNTHETIC threshold, not a measurement: model 1-sigma (dex) that brings |gap| to z combined sigma
    v = (gap / z) ** 2 - s ** 2
    return math.sqrt(v) if v > 0 else 0.0

for n, m, e, t in T[:4]:
    o, s = OBS[n]
    g = le(m, e) - o
    print('%s: theory-obs = %+.4f dex ; using rounded column = %+.3f ; gap/quoted obs error = %+.2f' % (n, g, t - o, g / s))
    n2 = need(g, s, 2)
    print('   SYNTHETIC model sigma needed: 1-sigma %.4f dex, 2-sigma %.4f dex (%.1f%% in N/H)' % (need(g, s, 1), n2, 100 * (10 ** n2 - 1)))
```

Output:

```text
max |recomputed - tabulated| over 15 rows = 0.0046 dex (two-decimal rounding allows 0.005)
D: theory-obs = +0.0103 dex ; using rounded column = +0.007 ; gap/quoted obs error = +1.47
   SYNTHETIC model sigma needed: 1-sigma 0.0076 dex, 2-sigma 0.0000 dex (0.0% in N/H)
4He: theory-obs = -0.0166 dex ; using rounded column = -0.012 ; gap/quoted obs error = -3.32
   SYNTHETIC model sigma needed: 1-sigma 0.0158 dex, 2-sigma 0.0066 dex (1.5% in N/H)
3He: theory-obs = -0.0230 dex ; using rounded column = -0.020 ; gap/quoted obs error = -0.29
   SYNTHETIC model sigma needed: 1-sigma 0.0000 dex, 2-sigma 0.0000 dex (0.0% in N/H)
7Li: theory-obs = +0.5193 dex ; using rounded column = +0.520 ; gap/quoted obs error = +5.19
   SYNTHETIC model sigma needed: 1-sigma 0.5096 dex, 2-sigma 0.2396 dex (73.6% in N/H)
```

[Light Chemical Elements in Stars: Mysteries and Unsolved Problems](https://doi.org/10.1007/s10511-018-9533-x) · [Accessible full text](https://arxiv.org/pdf/1809.06129)

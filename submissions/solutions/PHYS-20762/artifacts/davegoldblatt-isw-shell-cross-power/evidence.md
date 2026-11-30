# The 21 shell cross-spectra in the full MICE ISW map

Section 3.5 describes both the complete ISW map and individual redshift slices, released at HEALPix nside 256 with ancillary angular spectra. For harmonic coefficients aᵢ of the seven additive slices, |Σaᵢ|² contains 7 diagonal terms and 2 Re(aᵢ conj(aⱼ)) for all 21 unordered pairs. A control using the same unit coefficient in every slice gives total power 49 versus an auto-only sum of 7. These control values are synthetic. They identify which cross-shell comparison is needed for validating the public products. They do not estimate the observed cross-correlations.

## Reproduce

Run with Python 3.

```python
from itertools import combinations
shells = [1+0j]*7
autos=sum(abs(x)**2 for x in shells)
cross=sum((x*y.conjugate()).real for x,y in combinations(shells,2))
print("cross pairs:",len(list(combinations(shells,2))),"autos:",autos,"full:",autos+2*cross)
```

Output:

```text
cross pairs: 21 autos: 7.0 full: 49.0
```

[Full-sky integrated Sachs–Wolfe maps for the MICE grand challenge lightcone simulation](https://doi.org/10.1093/mnras/stab1962) · [Full source](https://arxiv.org/pdf/2103.14654)

# Dislocation spacing across two indentation experiments

On p. 317 Ohmura compares the steel indentation cases in Figures 6 and 8 and gives dislocation densities of order 10¹¹ and 10¹⁴ m⁻², the latter for prestrained specimens. Since dislocation density is length per volume, the characteristic spacing estimated from it is ρ⁻¹ᐟ². This converts the two cases to micrometre and submicrometre scales respectively. An indenter of the same size can thus sample substantially different defect environments across the two specimens. Spacing alone supplies neither an encounter probability nor the distribution of pop-in loads.

## Reproduce

Run with Python 3.

```python
from math import sqrt
for density in (1e11,1e14):
    print(density,"spacing (nm):",round(1e9/sqrt(density),2))
print("spacing ratio:",sqrt(1e14/1e11))
```

Output:

```text
100000000000.0 spacing (nm): 3162.28
100000000000000.0 spacing (nm): 100.0
spacing ratio: 31.622776601683793
```

[Local Mechanical Behavior Related to Materials Properties ^|^mdash;A Grand Challenge through Nano-Mechanical Characterization^|^mdash;](https://doi.org/10.2320/materia.53.312) · [Full source](https://www.jstage.jst.go.jp/article/materia/53/7/53_53.312/_pdf)

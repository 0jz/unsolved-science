# What a 10% hydration volume contraction implies about linear strain

The ZrW₂O₈ example illustrates that host geometry itself can respond strongly to water. The determinant of the deformation equals the volume ratio. A uniform scaling by 0.9^(1/3) in three directions and a 0.9 scaling along one direction with the other two unchanged both give determinant 0.9. They predict different linear shifts. The one-axis model is a diagnostic alternative, not a claim about the crystalline symmetry of ZrW₂O₈. The conversion concerns the whole host’s reported volume and cannot identify a pore diameter without a structural model.

## Reproduce

Run with Python 3.

```python
from math import prod
for stretches in ((0.9**(1/3),)*3,(0.9,1,1)):
    print("axis factors",tuple(round(s,6) for s in stretches),"volume",round(prod(stretches),6))
```

Output:

```text
axis factors (0.965489, 0.965489, 0.965489) volume 0.9
axis factors (0.9, 1, 1) volume 0.9
```

[Open questions on water confined in nanoporous materials](https://doi.org/10.1038/s42004-021-00544-9) · [Full source](https://www.nature.com/articles/s42004-021-00544-9.pdf)

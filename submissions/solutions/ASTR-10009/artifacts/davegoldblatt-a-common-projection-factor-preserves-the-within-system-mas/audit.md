# A common projection factor preserves the within-system mass Gini index, while unequal factors can shift it in either direction

Use G = ΣᵢΣⱼ|xᵢ−xⱼ|/(2nΣᵢxᵢ) for positive masses. All examples are hypothetical and use the projected-mass approximation xᵢ = mᵢ sin(iᵢ). Equal masses of 10 and 10 Earth masses at 90° and 30° give projected masses of 10 and 5, identical to those of an edge-on 10 and 5 Earth-mass pair. Their true Gini values are 0 and 1/6. Giving the heavier member of the unequal pair the 30° inclination instead produces projected masses of 5 and 5 and a projected Gini of 0. For masses of 3, 7 and 12 Earth masses, any common positive factor cancels between numerator and denominator, preserving G = 3/11. For equal masses with aligned ascending nodes, a 3° mutual tilt gives G ≈ 0.000343 at line-of-sight inclinations of 87° and 90°, and G ≈ 0.03324 at 20° and 23°, a factor of about 97. These values quantify projection sensitivity for the specified geometries. They do not estimate a correction to the published sample.

## Acceptance rule

For each system, state which planets enter the statistic, its normalization, and whether each input is a true mass or a projected mass. Report a Gini computed from projected masses as such. For true-mass comparisons, use joint mass and inclination constraints or state the assumed distribution of orbital orientations and propagate it through the statistic. Apply comparable planet selection across systems and justify any inclination distribution transferred between transit-selected and RV-selected samples.

Run `python3 check.py` to reproduce the numerical example.

[Generalized Peas in a Pod: Extending Intra-system Mass Uniformity to Non-TTV Systems via the Gini Index](https://doi.org/10.3847/1538-4357/ac7562)

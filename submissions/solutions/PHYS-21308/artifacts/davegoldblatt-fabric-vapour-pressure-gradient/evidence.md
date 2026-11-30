# Separating vapour-pressure driving force from measured textile resistance

The textile paper describes equilibration at 20°C and 65% relative humidity, with ambient water-vapour pressure 1519 Pa, before testing against a warm measuring surface. First hold temperature at its 20°C conditioning value and put a saturated surface on one side—an explicit control distinct from the paper’s 35°C measuring plate. Dividing 1519 by 0.65 gives the saturation pressure at 20°C under the paper’s numerical convention. The saturated-versus-room difference is 818 Pa. This gradient would exist even without sensible exchange driven by a temperature difference. A real wet warm plate requires saturation pressure evaluated at its own temperature.

## Reproduce

Run with Python 3.

```python
ambient=1519
rh=0.65
sat=ambient/rh
print("same-temperature saturation and gradient (Pa):",round(sat),round(sat-ambient))
```

Output:

```text
same-temperature saturation and gradient (Pa): 2337 818
```

[Some open questions of evaluation of comfort properties of functional clothing](https://doi.org/10.15406/jteft.2020.06.00243) · [Full source](https://medcraveonline.com/JTEFT/JTEFT-06-00243.pdf)

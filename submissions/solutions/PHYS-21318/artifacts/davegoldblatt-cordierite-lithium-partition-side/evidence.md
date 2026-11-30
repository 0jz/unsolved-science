# Which partition data place lithium in cordierite rather than melt?

The Acosta-Vigil natural series in Table 2 lies wholly above one for cordierite, whereas both endpoints of the temperature-dependent experimental series lie below one. Under the definition Kd=Cmineral/Cmelt, equal masses of the two phases would place Kd/(1+Kd) of their combined Li in the mineral. This yields 58.8–66.1% for the natural series and 10.7–30.6% for the experimental endpoints. The equal-mass construction isolates the effect of calibration. It neither predicts actual mineral modes nor replaces the paper’s multicomponent melting model.

## Reproduce

Run with Python 3.

```python
for kd in (1.43,1.95,0.44,0.12):
    print("Kd",kd,"mineral share at equal phase masses",round(kd/(1+kd),4))
```

Output:

```text
Kd 1.43 mineral share at equal phase masses 0.5885
Kd 1.95 mineral share at equal phase masses 0.661
Kd 0.44 mineral share at equal phase masses 0.3056
Kd 0.12 mineral share at equal phase masses 0.1071
```

[Lithium mobilisation during metapelite melting: insights and open questions](https://doi.org/10.21203/rs.3.rs-7104523/v1) · [Full source](https://www.researchsquare.com/article/rs-7104523/latest.pdf)

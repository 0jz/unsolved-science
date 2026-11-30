# What a uniform energy-error bound would imply for barriers

The review reports a barrier-method error of 0.74 ± 0.06 eV alongside an underlying energy error of 0.008 eV. Suppose, as a conditional test, that the latter is a uniform absolute error at every configuration in the same path domain. Taking a maximum along each path preserves that error ceiling, as does taking the infimum over those paths. Subtracting a reference minimum measured on the same scale can add at most another 0.008 eV.

The resulting 0.016 eV ceiling is far below 0.74 eV. A mean test error places no such limit on a rarely sampled saddle region. Errors with different per-system normalizations cannot be compared using this bound either. This calculation establishes what the smaller number would have to mean before it could certify a barrier.

## Reproduce

Run with Python 3.

```python
energy_error = 0.008
barrier_error = 0.74
print("uniform barrier ceiling, eV:",2*energy_error)
print("measured error / conditional ceiling:",barrier_error/(2*energy_error))
```

Output:

```text
uniform barrier ceiling, eV: 0.016
measured error / conditional ceiling: 46.25
```

[Six Open Questions in Machine-Learned Interatomic Potential Foundation Models](https://doi.org/10.48550/arxiv.2606.07327) · [Full paper](https://arxiv.org/pdf/2606.07327)

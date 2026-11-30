# Where the cosmological fit gains its improvement at fixed scalar slope

At fixed scalar slope c = 0.1, Table II gives best-fit H₀ values of 68.13 and 69.12 km/s/Mpc for zero coupling and the fitted coupling c̃ = 0.30, respectively. The shift is +0.99 km/s/Mpc. Table I reports χ² differences against a common ΛCDM reference, so subtracting the same two columns cancels that reference. The HST contribution changes by −4.62 − 0.72 = −5.34, while total χ² changes by −3.21 − 1.77 = −4.98. The remaining likelihood terms therefore worsen by 0.36 in aggregate. With χ² = −2 ln L up to a common constant, the total change corresponds to a gain of 2.49 in best-fit log likelihood. Both fits include the local H₀ likelihood. The shift measures how the fitted expansion rate responds to allowing the coupling in this data combination.

## Reproduce

Run with Python 3.

```python
h0_shift = 69.12 - 68.13
hst_change = -4.62 - 0.72
total_change = -3.21 - 1.77
print(f'Best-fit H0 shift (km/s/Mpc): {h0_shift:+.2f}')
print(f'HST chi-square change: {hst_change:+.2f}')
print(f'Total chi-square change: {total_change:+.2f}')
print(f'Other terms combined: {total_change - hst_change:+.2f}')
print(f'Best-fit log-likelihood change: {-total_change / 2:+.2f}')
```

Output:

```text
Best-fit H0 shift (km/s/Mpc): +0.99
HST chi-square change: -5.34
Total chi-square change: -4.98
Other terms combined: +0.36
Best-fit log-likelihood change: +2.49
```

[H0 tension, swampland conjectures, and the epoch of fading dark matter](https://doi.org/10.1103/physrevd.103.043523) · [Full paper](https://arxiv.org/pdf/1906.08261)

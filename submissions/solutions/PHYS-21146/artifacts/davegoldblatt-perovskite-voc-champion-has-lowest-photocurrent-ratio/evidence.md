# The perovskite cell closest to its voltage limit is the one furthest from its current limit

Table II defines voltage loss as the Shockley–Queisser voltage at the indicated band gap minus the measured open-circuit voltage. For Liu 2019, 1.26 V plus 0.065 V gives a reference voltage of 1.325 V. The same row reports a short-circuit current-density fraction of 0.803, so both comparisons use the reference for that device.

The perspective examines Liu 2019 by successively bringing fill factor, voltage and current density to ideal values. The table alone gives fractional deficits of 4.9% in voltage and 19.7% in current density. Their ratio describes this device at the precision of the tabulated values. Identifying a current-loss mechanism or quantifying its contribution to efficiency requires information beyond these two fractions.

## Reproduce

Run with Python 3.

```python
# Table II: device, Voc (V), voltage loss (V), Jsc/Jsc_SQ.
rows = [
    ('Jeon 2018', 1.13, .160, .924),
    ('Luo 2018', 1.18, .140, .840),
    ('Turren-Cruz 2018', 1.08, .179, .893),
    ('Stolterfoht 2018', 1.15, .197, .886),
    ('Saidaminov 2018', 1.16, .170, .881),
    ('Zheng 2018', 1.13, .184, .888),
    ('Wang 2017', 1.14, .194, .897),
    ('Saliba 2016', 1.18, .173, .924),
    ('Tan 2017', 1.17, .155, .849),
    ('Yang 2017', 1.10, .173, .913),
    ('Abdi-Jalebi 2018, 1.56 eV', 1.17, .117, .862),
    ('Abdi-Jalebi 2018, 1.78 eV', 1.23, .263, .890),
    ('Hou 2017', 1.17, .164, .899),
    ('Anaraki 2016', 1.18, .163, .906),
    ('Liu 2019', 1.26, .065, .803),
]
fractions = [(name, v / (v + loss), j) for name, v, loss, j in rows]
v_max = max(v for _, v, _ in fractions)
j_min = min(j for _, _, j in fractions)
print(f'Highest voltage fraction ({v_max:.1%}):', [n for n, v, j in fractions if v == v_max])
print(f'Lowest current fraction ({j_min:.1%}):', [n for n, v, j in fractions if j == j_min])
for name, v, j in fractions:
    if v == v_max and j == j_min:
        print(f'{name}: voltage deficit {1-v:.1%}, current deficit {1-j:.1%}, ratio {(1-j)/(1-v):.2f}')
```

Output:

```text
Highest voltage fraction (95.1%): ['Liu 2019']
Lowest current fraction (80.3%): ['Liu 2019']
Liu 2019: voltage deficit 4.9%, current deficit 19.7%, ratio 4.02
```

[High open-circuit voltages in lead-halide perovskite solar cells: experiment, theory and open questions](https://doi.org/10.1098/rsta.2018.0286) · [Accessible full text](https://arxiv.org/pdf/1904.08752)

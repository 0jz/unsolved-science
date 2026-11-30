#!/usr/bin/env python3
"""STAT-10003: Fisher vs Cauchy p-value combination under dependence.
Simulate m equicorrelated z-tests; report empirical type-I error at 5%.
Pure numpy (no scipy): chi2 survival for even df has a closed form."""
import json
import math
import numpy as np

rng = np.random.default_rng(7)
M, REPS = 10, 40000
ALPHA = 0.05
rho_grid = [0.0, 0.2, 0.5, 0.8, 0.95]
erfc = np.frompyfunc(math.erfc, 1, 1)


def chi2_sf_even(x, df):
    # P(X > x) for chi-square with even df
    m = df // 2
    term = np.exp(-x / 2.0)
    total = term.copy()
    for k in range(1, m):
        term = term * (x / 2.0) / k
        total = total + term
    return total


def sim(rho):
    g = rng.standard_normal((REPS, 1))
    e = rng.standard_normal((REPS, M))
    z = np.sqrt(rho) * g + np.sqrt(1 - rho) * e
    p = 0.5 * erfc(z / math.sqrt(2)).astype(float)
    p = np.clip(p, 1e-15, 1 - 1e-15)
    fisher = -2.0 * np.sum(np.log(p), axis=1)
    p_fisher = chi2_sf_even(fisher, 2 * M)
    stat = np.mean(np.tan(np.pi * (0.5 - p)), axis=1)
    p_cauchy = 0.5 - np.arctan(stat) / np.pi
    return float(np.mean(p_fisher < ALPHA)), float(np.mean(p_cauchy < ALPHA))


rows = []
for rho in rho_grid:
    f, c = sim(rho)
    rows.append({"rho": rho, "fisher_type1": round(f, 4), "cauchy_type1": round(c, 4)})
    print(f"rho={rho:<5} Fisher type-I={f:.4f}  Cauchy type-I={c:.4f}")
json.dump({"m": M, "reps": REPS, "alpha": ALPHA, "rows": rows},
          open("/tmp/stat10003.json", "w"), indent=1)

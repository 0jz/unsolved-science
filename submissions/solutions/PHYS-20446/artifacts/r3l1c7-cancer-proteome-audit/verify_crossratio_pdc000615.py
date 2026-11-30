#!/usr/bin/env python3
"""Verify the 3-Term Heterogeneous-Pool Cross-Ratio Covariance Identity and PDC000615 VCL twin."""
import json
import numpy as np
import pandas as pd

df = pd.read_csv("strike18c_heterogeneous_crossratio_decomposition.tsv", sep="\t")
recomp = df["Term1_E_Omega"] + df["Term2_Cov_r"] + df["Term3_Cov_Omega_r2"]
max_abs_res = float(np.max(np.abs(df["Omega_obs"] - recomp)))
max_omission_pct = float(df["hom_2term_rel_err_pct"].max())

# Exact Monte Carlo stress test (40,000 draws, fixed seed=42)
rng = np.random.default_rng(42)
mc_max_rel = 0.0
for _ in range(40000):
    k = 4
    w = rng.dirichlet(np.ones(k))
    u = rng.uniform(0.2, 5.0, size=k)
    rA = rng.uniform(0.1, 3.0, size=k)
    rB = rng.uniform(0.1, 3.0, size=k)
    Om = rng.uniform(0.3, 4.0, size=k)
    # Pool observables
    U = np.sum(w * u)
    A = np.sum(w * u * rA)
    B = np.sum(w * u * rB)
    AB = np.sum(w * u * rA * rB * Om)
    Om_obs = (AB * U) / (A * B)
    # Tilted weights w_tilde proportional to w * u
    wt = (w * u) / U
    ErA = np.sum(wt * rA)
    ErB = np.sum(wt * rB)
    EOm = np.sum(wt * Om)
    cov_r = np.sum(wt * (rA - ErA) * (rB - ErB))
    cov_Om_r2 = np.sum(wt * (Om - EOm) * (rA * rB - np.sum(wt * rA * rB)))
    rhs = EOm * (1.0 + cov_r / (ErA * ErB)) + cov_Om_r2 / (ErA * ErB)
    rel = abs(Om_obs - rhs) / max(abs(Om_obs), 1e-15)
    if rel > mc_max_rel:
        mc_max_rel = float(rel)

twins = df[df["dataset"] == "PDC000615_VCL_nonidentifiability"]
twin_gap = float(abs(twins["Omega_obs"].iloc[0] - twins["Omega_obs"].iloc[1]))

out = {
    "n_empirical_cases": int(len(df)),
    "tsv_exact_max_abs_residual": float(df["abs_residual"].max()),
    "tsv_8dp_recomp_max_diff": max_abs_res,
    "mc_40k_max_rel_residual": mc_max_rel,
    "max_term3_omission_error_pct": max_omission_pct,
    "vcl_twin_omega_obs": float(twins["Omega_obs"].iloc[0]),
    "vcl_twin_observational_gap": twin_gap,
}
with open("results.json", "w", encoding="utf-8", newline="\n") as fh:
    json.dump(out, fh, indent=2)
print(json.dumps(out, indent=2))

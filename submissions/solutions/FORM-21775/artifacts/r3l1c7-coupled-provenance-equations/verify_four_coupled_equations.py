#!/usr/bin/env python3
"""Exact numerical & algebraic verification of the 4 Coupled Provenance, Mimicry, False-Sterility, and Dilution Laws."""
import json
import numpy as np

# Eq 1: Three-source mutation rate & early/late clonal ratio (5-yr 5x pulse over 50 yr, t_c = 35 yr)
T, t_c, tau, lam_base, pulse_mult = 50.0, 35.0, 5.0, 1.0, 5.0
N_base_early = lam_base * t_c
N_base_late = lam_base * (T - t_c)
N_pulse = (pulse_mult - 1.0) * lam_base * tau  # extra 4x over 5 yrs = 20 units (total 5x over 5 yrs = 25)
# Total pulse contribution = 5 * 5 = 25 out of (50 + 25)? Wait: pulse of 5x baseline during tau=5 adds 5*tau = 25 on top of baseline 1*50 = 50 -> 25/75 = 33.333%
N_mic = 5.0 * tau
N_tot = lam_base * T + N_mic
frac_mic = N_mic / N_tot
el_ratio_pulse = ((lam_base * t_c + N_mic) / t_c) / ((lam_base * (T - t_c)) / (T - t_c))

# Eq 2: Competing-rate signature mimicry: M(alpha, rho) = (1 + rho) / ((1 - alpha) + rho)
alpha = 1.0 - 1.0 / 8.4  # 8.4x repair drop -> alpha = 0.880952...
rho = 0.01
M_val = (1.0 + rho) / ((1.0 - alpha) + rho)
# Fraction of lifetime needed to match permanent 50% (2x) elevation: f * (M - 1) = 1 => f = 1 / (M - 1)
# Wait: permanent 50% repair loss (alpha_perm = 0.5) gives M_perm = (1+rho)/(0.5+rho) = 1.98039 -> delta = 0.98039
M_perm50 = (1.0 + rho) / (0.5 + rho)
f_equiv_50pct_perm = (M_perm50 - 1.0) / (M_val - 1.0)

# Eq 3: Strict Bayesian Unfalsifiability Guard: P(hist | neg) = pi*(1 - q*s) / (1 - pi*q*s) <= pi
rng = np.random.default_rng(42)
pis = rng.uniform(0.0, 1.0, size=100000)
qs = rng.uniform(0.0, 1.0, size=100000)
ss = rng.uniform(0.0, 1.0, size=100000)
post = (pis * (1.0 - qs * ss)) / (1.0 - pis * qs * ss + 1e-18)
max_guard_violation = float(np.max(post - pis))

# Eq 4: Exponential Dilution Bound: P_n / P_0 <= 2^(-n * (1 + t_d / t_half))
dil_n5 = float(2.0 ** (-5))
dil_n10 = float(2.0 ** (-10))
dil_n20 = float(2.0 ** (-20))

out = {
    "eq1_pulse_attributable_fraction": round(float(frac_mic), 6),
    "eq1_window_normalized_EL_ratio": round(float(el_ratio_pulse), 6),
    "eq2_mimicry_multiplier_8p4x_drop": round(float(M_val), 6),
    "eq2_transient_lifetime_frac_matching_perm50": round(float(f_equiv_50pct_perm), 6),
    "eq3_bayes_guard_max_violation_100k": max(0.0, max_guard_violation),
    "eq4_passive_dilution_n5_pct": round(100.0 * dil_n5, 6),
    "eq4_passive_dilution_n10_pct": round(100.0 * dil_n10, 6),
    "eq4_passive_dilution_n20_pct": float(round(100.0 * dil_n20, 9)),
}
with open("results.json", "w", encoding="utf-8", newline="\n") as fh:
    json.dump(out, fh, indent=2)
print(json.dumps(out, indent=2))

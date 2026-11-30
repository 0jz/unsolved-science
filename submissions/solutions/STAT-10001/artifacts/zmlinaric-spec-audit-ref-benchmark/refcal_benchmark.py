#!/usr/bin/env python3
"""STAT-10001 reference benchmark: detecting and correcting systematic error with an
external reference (negative controls / calibration standards with known truth).

Python 3.10+, standard library only. Deterministic: every cell has its own string-seeded RNG.

    python refcal_benchmark.py --out refcal_results.json

Data-generating process (one trial):
    target      y_T = theta + b_T + e_T,  e_T ~ N(0, s_T^2),  s_T = SIGMA / sqrt(n)
    references  y_k = 0     + b_k + e_k,  e_k ~ N(0, s_k^2),  s_k = SIGMA / sqrt(n_k), k = 1..K
                n_k = n * r_k, r_k log-uniform on [1/4, 4]
    bias        b_k ~ N(mu, tau^2) i.i.d.;  b_T ~ N(mu + delta, tau^2)
    delta != 0 means the reference set is NOT exchangeable with the target.

A method sees only (y_T, s_T, [(y_k, s_k)]) and returns (estimate, standard error);
its 95% interval is estimate +/- z * standard error.

Methods
    NAIVE     ignore systematic error                         (proposed public baseline 0)
    REF_MEAN  subtract the inverse-variance mean of the references
    REF_CAL   random-effects calibration: DerSimonian-Laird estimate of (mu, tau^2) from the
              references; subtract mu, add tau^2 and Var(mu_hat)  (proposed public baseline 1)
    ORACLE    knows mu and tau (not delta): the floor for any method when delta = 0
Detection
    DETECT_REF  reject "no systematic error" when sum_k (y_k/s_k)^2 exceeds the chi-square(K)
                0.95 quantile.

Metric: interval score (Gneiting & Raftery 2007), a proper scoring rule, lower is better:
    IS = (u - l) + (2/ALPHA) * (l - x)_+ + (2/ALPHA) * (x - u)_+
reported relative to the closed-form ORACLE score at delta = 0, w * (4/ALPHA) * phi(z),
with w = sqrt(s_T^2 + tau^2). Relative score 1.0 = oracle.

This is established methodology (negative-control empirical calibration; random-effects
meta-analysis). The script is a benchmark definition with baselines, not a new method.
"""
import argparse
import json
import math
import random
from statistics import NormalDist

SIGMA = 5.0
THETA = 3.0
ALPHA = 0.05
TRIALS = 4000
N_GRID = (20, 200, 2000)
K_GRID = (5, 20, 100)
SCENARIOS = {  # name: (mu, tau, delta)
    "A_null": (0.0, 0.0, 0.0),
    "B_shared_offset": (1.0, 0.0, 0.0),
    "C_offset_plus_heterogeneity": (1.0, 0.5, 0.0),
    "D_heterogeneity_only": (0.0, 0.5, 0.0),
    "E_exchangeability_violated": (1.0, 0.5, 1.0),
}
METHODS = ("NAIVE", "REF_MEAN", "REF_CAL", "ORACLE")
ND = NormalDist()
Z = ND.inv_cdf(1 - ALPHA / 2)
ORACLE_UNIT = (4 / ALPHA) * ND.pdf(Z)  # oracle interval score per unit of w at delta = 0


def gammaincc(a, x):
    """Regularized upper incomplete gamma function Q(a, x)."""
    if x <= 0:
        return 1.0
    lead = math.exp(-x + a * math.log(x) - math.lgamma(a))
    if x < a + 1:  # series for P(a, x)
        ap, term = a, 1.0 / a
        total = term
        for _ in range(100000):
            ap += 1
            term *= x / ap
            total += term
            if abs(term) < abs(total) * 1e-15:
                break
        return 1.0 - total * lead
    tiny = 1e-300  # continued fraction, modified Lentz
    b = x + 1 - a
    c = 1 / tiny
    d = 1 / b
    h = d
    for i in range(1, 100000):
        an = -i * (i - a)
        b += 2
        d = an * d + b
        d = tiny if abs(d) < tiny else d
        c = b + an / c
        c = tiny if abs(c) < tiny else c
        d = 1 / d
        step = d * c
        h *= step
        if abs(step - 1) < 1e-15:
            break
    return h * lead


def chi2_sf(q, k):
    return gammaincc(k / 2, q / 2)


def naive(y, s, ys, ss):
    return y, s


def ref_mean(y, s, ys, ss):
    w = [1 / (v * v) for v in ss]
    sw = sum(w)
    m = sum(wi * yi for wi, yi in zip(w, ys)) / sw
    return y - m, math.sqrt(s * s + 1 / sw)


def ref_cal(y, s, ys, ss):
    w = [1 / (v * v) for v in ss]
    sw = sum(w)
    m = sum(wi * yi for wi, yi in zip(w, ys)) / sw
    q = sum(wi * (yi - m) ** 2 for wi, yi in zip(w, ys))
    c = sw - sum(wi * wi for wi in w) / sw
    tau2 = max(0.0, (q - (len(ys) - 1)) / c) if c > 0 else 0.0
    w2 = [1 / (v * v + tau2) for v in ss]
    sw2 = sum(w2)
    mu = sum(wi * yi for wi, yi in zip(w2, ys)) / sw2
    return y - mu, math.sqrt(s * s + tau2 + 1 / sw2)


def detect_ref(ys, ss):
    q0 = sum((yi / si) ** 2 for yi, si in zip(ys, ss))
    return chi2_sf(q0, len(ys)) < ALPHA


def run_cell(name, n, k, trials):
    mu, tau, delta = SCENARIOS[name]
    rng = random.Random(f"STAT-10001|{name}|n={n}|K={k}")
    s_t = SIGMA / math.sqrt(n)
    w_or = math.sqrt(s_t * s_t + tau * tau)
    lo_r, hi_r = math.log(0.25), math.log(4.0)
    acc = {m: [0, 0.0, 0.0, 0.0, 0.0] for m in METHODS}  # cover, width, sq err, score, score^2
    detected = 0
    for _ in range(trials):
        ss = [SIGMA / math.sqrt(n * math.exp(rng.uniform(lo_r, hi_r))) for _ in range(k)]
        ys = [rng.gauss(mu, tau) + rng.gauss(0.0, si) for si in ss]
        y = THETA + rng.gauss(mu + delta, tau) + rng.gauss(0.0, s_t)
        detected += detect_ref(ys, ss)
        outs = (naive(y, s_t, ys, ss), ref_mean(y, s_t, ys, ss), ref_cal(y, s_t, ys, ss), (y - mu, w_or))
        for m, (est, se) in zip(METHODS, outs):
            lo, hi = est - Z * se, est + Z * se
            score = hi - lo
            if THETA < lo:
                score += (2 / ALPHA) * (lo - THETA)
            elif THETA > hi:
                score += (2 / ALPHA) * (THETA - hi)
            a = acc[m]
            a[0] += lo <= THETA <= hi
            a[1] += hi - lo
            a[2] += (est - THETA) ** 2
            a[3] += score
            a[4] += score * score
    unit = w_or * ORACLE_UNIT
    cell = {"scenario": name, "mu": mu, "tau": tau, "delta": delta, "n": n, "K": k, "trials": trials,
            "target_se": s_t, "detect_rate": detected / trials, "oracle_score_unit": unit, "methods": {}}
    for m in METHODS:
        c, wd, se2, sc, sc2 = acc[m]
        mean_sc = sc / trials
        sd_sc = math.sqrt(max(0.0, sc2 / trials - mean_sc ** 2))
        cell["methods"][m] = {"coverage": c / trials, "mean_width": wd / trials, "rmse": math.sqrt(se2 / trials),
                              "interval_score": mean_sc, "interval_score_mc_se": sd_sc / math.sqrt(trials),
                              "relative_score": mean_sc / unit}
    return cell


def closed_form_coverage(shift, spread, half):
    """P(|d| <= half) for d ~ N(shift, spread^2)."""
    return ND.cdf((half - shift) / spread) - ND.cdf((-half - shift) / spread)


def self_check(cells):
    """Compare simulated coverage / detection with closed forms; return the largest |z|."""
    worst = 0.0
    for c in cells:
        t, s_t = c["trials"], c["target_se"]
        w = math.sqrt(s_t ** 2 + c["tau"] ** 2)
        exp = {"NAIVE": closed_form_coverage(c["mu"] + c["delta"], w, Z * s_t),
               "ORACLE": closed_form_coverage(c["delta"], w, Z * w)}
        if c["scenario"] == "A_null":
            exp["DETECT"] = ALPHA
        for key, p in exp.items():
            obs = c["detect_rate"] if key == "DETECT" else c["methods"][key]["coverage"]
            se = math.sqrt(max(p * (1 - p), 1e-12) / t)
            if p < 1e-9 or p > 1 - 1e-9:
                z = 0.0 if abs(obs - p) < 1e-9 else float("inf")
            else:
                z = abs(obs - p) / se
            worst = max(worst, z)
    return worst


def summarise(cells):
    out = {}
    for name in SCENARIOS:
        sub = [c for c in cells if c["scenario"] == name]
        out[name] = {m: {"mean_relative_score": sum(c["methods"][m]["relative_score"] for c in sub) / len(sub),
                         "min_coverage": min(c["methods"][m]["coverage"] for c in sub),
                         "max_coverage": max(c["methods"][m]["coverage"] for c in sub)} for m in METHODS}
    ident = [c for c in cells if c["delta"] == 0.0]
    out["suite_identifiable_A_to_D"] = {
        m: sum(c["methods"][m]["relative_score"] for c in ident) / len(ident) for m in METHODS}
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out", default="refcal_results.json")
    ap.add_argument("--trials", type=int, default=TRIALS)
    args = ap.parse_args()
    cells = [run_cell(name, n, k, args.trials) for name in SCENARIOS for n in N_GRID for k in K_GRID]
    result = {"benchmark": "STAT-10001 reference-calibration benchmark", "version": 1,
              "config": {"sigma": SIGMA, "theta": THETA, "alpha": ALPHA, "trials": args.trials,
                         "n_grid": list(N_GRID), "K_grid": list(K_GRID),
                         "scenarios": {k: dict(zip(("mu", "tau", "delta"), v)) for k, v in SCENARIOS.items()},
                         "seed_rule": "random.Random('STAT-10001|<scenario>|n=<n>|K=<K>')"},
              "self_check_max_abs_z": self_check(cells), "summary": summarise(cells), "cells": cells}
    with open(args.out, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(result, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print(f"cells={len(cells)} trials={args.trials} self_check_max_abs_z={result['self_check_max_abs_z']:.2f}")
    for name, row in result["summary"].items():
        if name.startswith("suite"):
            print(name, {m: round(v, 3) for m, v in row.items()})
        else:
            print(name, {m: (round(v["mean_relative_score"], 3), round(v["min_coverage"], 3)) for m, v in row.items()})


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
ECON-0001 attempt: degree-imputed 1-hop linear-in-means (LIM) heterogeneous TTE
under partially observed networks.

Primary estimator: lim_imputed_1hop
  OLS: Y ~ 1 + X + Z + Z*X + M1_imp + M1_imp*X
  M1_imp = (d_obs * M_obs + (k - d_obs) * p_treat) / k
  with known design degree k (ring-regular in the MC suite).
  SE: network-robust sandwich over observed distance-2 neighborhood, HC1 inflation.

Comparators: hajek_hard on the observed graph (Aronow–Samii style exclusive exposure).

Regimes (fixed seeds)
  R1 oracle_1hop:         full graph, γ2=0
  R2 mcar50_1hop:         MCAR p_obs=0.5, γ2=0
  R3 mcar50_2hop:         MCAR p_obs=0.5, γ2>0  (spillover misspecification)
  R4 mnar_posttreat_1hop: post-treatment nomination MNAR (same-Z edges retained more), γ2=0

Catalog band: empirical 95% CI coverage in [0.94, 0.96].
"""
from __future__ import annotations

import argparse
import json
import math
import pathlib
import time
from typing import Any

import numpy as np

Z95 = 1.959963984540054
PASS_LO, PASS_HI = 0.94, 0.96


def ring_k_regular(n: int, k_half: int = 2) -> list[np.ndarray]:
    adj = [set() for _ in range(n)]
    for i in range(n):
        for step in range(1, k_half + 1):
            j = (i + step) % n
            adj[i].add(j)
            adj[j].add(i)
    return [np.fromiter(sorted(s), dtype=np.int32) for s in adj]


def two_hop(adj: list[np.ndarray]) -> list[np.ndarray]:
    sets = [set(a.tolist()) for a in adj]
    out: list[np.ndarray] = []
    for i, a in enumerate(adj):
        hop2: set[int] = set()
        for j in a:
            hop2.update(int(x) for x in adj[int(j)])
        hop2.discard(i)
        hop2.difference_update(sets[i])
        out.append(np.fromiter(sorted(hop2), dtype=np.int32) if hop2 else np.zeros(0, dtype=np.int32))
    return out


def observe_mcar(adj: list[np.ndarray], p_obs: float, rng: np.random.Generator) -> list[np.ndarray]:
    n = len(adj)
    obs: list[set[int]] = [set() for _ in range(n)]
    for i in range(n):
        for j in adj[i]:
            jj = int(j)
            if i < jj and rng.random() < p_obs:
                obs[i].add(jj)
                obs[jj].add(i)
    return [np.fromiter(sorted(s), dtype=np.int32) if s else np.zeros(0, dtype=np.int32) for s in obs]


def observe_mnar_posttreatment(
    adj: list[np.ndarray],
    z: np.ndarray,
    rng: np.random.Generator,
    p_same: float = 0.85,
    p_diff: float = 0.25,
) -> list[np.ndarray]:
    """Post-treatment nomination MNAR: same-Z ties reported more often than cross-Z ties.

    Models surveys that ask 'name alters who also enrolled / were treated with you'
    after assignment — edge observation then depends on treatment, breaking MCAR
    imputation for neighbor treatment means.
    """
    n = len(adj)
    obs: list[set[int]] = [set() for _ in range(n)]
    for i in range(n):
        for j in adj[i]:
            jj = int(j)
            if i >= jj:
                continue
            p = p_same if int(z[i]) == int(z[jj]) else p_diff
            if rng.random() < p:
                obs[i].add(jj)
                obs[jj].add(i)
    return [np.fromiter(sorted(s), dtype=np.int32) if s else np.zeros(0, dtype=np.int32) for s in obs]


def imputed_m1(z: np.ndarray, nb: np.ndarray, k: int, p_treat: float) -> float:
    d = int(len(nb))
    if d == 0:
        return p_treat
    m_obs = float(z[nb].mean())
    if d >= k:
        return m_obs
    return (d * m_obs + (k - d) * p_treat) / k


def lim_imputed_1hop(
    y: np.ndarray,
    z: np.ndarray,
    x: np.ndarray,
    obs_adj: list[np.ndarray],
    obs_n2: list[np.ndarray],
    k: int,
    p_treat: float = 0.5,
) -> dict[str, float]:
    n = len(y)
    m1 = np.array([imputed_m1(z, obs_adj[i], k, p_treat) for i in range(n)], dtype=np.float64)
    Xmat = np.column_stack([np.ones(n), x, z, z * x, m1, m1 * x])
    coef, _, _, _ = np.linalg.lstsq(Xmat, y, rcond=None)
    resid = y - Xmat @ coef
    xtx_inv = np.linalg.pinv(Xmat.T @ Xmat)
    scores = Xmat * resid[:, None]
    meat = np.zeros((6, 6), dtype=np.float64)
    for i in range(n):
        dep = {i}
        dep.update(int(j) for j in obs_adj[i])
        dep.update(int(j) for j in obs_n2[i])
        si = scores[i]
        for j in dep:
            meat += np.outer(si, scores[j])
    meat *= n / max(n - 6, 1)
    cov = xtx_inv @ meat @ xtx_inv
    xbar = float(x.mean())
    g = np.array([0.0, 0.0, 1.0, xbar, 1.0, xbar], dtype=np.float64)
    est = float(g @ coef)
    se = float(math.sqrt(max(float(g @ cov @ g), 1e-18)))
    return {"estimate": est, "se": se, "halfwidth": Z95 * se}


def hajek_hard(y: np.ndarray, z: np.ndarray, obs_adj: list[np.ndarray], p_treat: float = 0.5) -> dict[str, float] | None:
    n = len(y)
    pi = np.array([p_treat ** (1 + len(obs_adj[i])) for i in range(n)], dtype=np.float64)
    e1 = np.zeros(n)
    e0 = np.zeros(n)
    for i in range(n):
        nb = obs_adj[i]
        if z[i] == 1 and (len(nb) == 0 or np.all(z[nb] == 1)):
            e1[i] = 1.0
        if z[i] == 0 and (len(nb) == 0 or np.all(z[nb] == 0)):
            e0[i] = 1.0
    w1 = e1 / pi
    w0 = e0 / pi
    sw1 = float(w1.sum())
    sw0 = float(w0.sum())
    if sw1 <= 0 or sw0 <= 0:
        return None
    mu1 = float((w1 * y).sum() / sw1)
    mu0 = float((w0 * y).sum() / sw0)
    est = mu1 - mu0
    lin = (w1 * (y - mu1)) / (sw1 / n) - (w0 * (y - mu0)) / (sw0 / n)
    var = float(np.sum((lin - lin.mean()) ** 2) / (n * (n - 1)))
    se = math.sqrt(max(var, 1e-18))
    return {"estimate": est, "se": se, "halfwidth": Z95 * se}


def summarize(name: str, estimates: list[float], halfwidths: list[float], truth: float) -> dict[str, Any]:
    est = np.asarray(estimates, dtype=np.float64)
    hw = np.asarray(halfwidths, dtype=np.float64)
    err = est - truth
    cover = float(np.mean(np.abs(err) <= hw))
    bias = float(err.mean())
    sd = float(err.std(ddof=1)) if len(err) > 1 else float("nan")
    return {
        "estimator": name,
        "n_draws_used": int(len(est)),
        "true_tte": round(truth, 6),
        "mean_estimate": round(float(est.mean()), 6),
        "bias": round(bias, 6),
        "sd": round(sd, 6),
        "rmse": round(float(np.sqrt(np.mean(err**2))), 6),
        "bias_over_sd": round(bias / sd, 6) if sd and sd > 0 else None,
        "ci95_coverage": round(cover, 6),
        "mean_ci95_halfwidth": round(float(hw.mean()), 6),
        "pass_coverage_band_0.94_0.96": bool(PASS_LO <= cover <= PASS_HI),
    }


def run_regime(
    regime: str,
    *,
    n: int,
    n_draws: int,
    seed: int,
    p_obs: float,
    gamma1: float,
    gamma2: float,
    missingness: str,
    k_half: int = 2,
) -> dict[str, Any]:
    rng = np.random.default_rng(seed)
    true_adj = ring_k_regular(n, k_half=k_half)
    true_n2 = two_hop(true_adj)
    k = 2 * k_half
    x = rng.normal(0.0, 1.0, size=n)

    # Pre-treatment observation mask for MCAR / oracle. For post-treatment MNAR the
    # observed graph is redrawn each draw as a function of Z.
    if missingness == "none" or p_obs >= 1.0:
        obs_adj_fixed: list[np.ndarray] | None = true_adj
    elif missingness == "mcar":
        obs_adj_fixed = observe_mcar(true_adj, p_obs, rng)
    elif missingness == "mnar_posttreat":
        obs_adj_fixed = None
    else:
        raise ValueError(missingness)

    alpha, beta_x, tau, tau_x, sigma = 1.0, 0.5, 1.5, 0.8, 0.5
    truth = float(np.mean(tau + tau_x * x) + gamma1 + gamma2)

    lim_e: list[float] = []
    lim_h: list[float] = []
    haj_e: list[float] = []
    haj_h: list[float] = []
    mean_obs_deg = 0.0

    for _ in range(n_draws):
        z_int = rng.integers(0, 2, size=n, dtype=np.int32)
        z = z_int.astype(np.float64)
        if obs_adj_fixed is None:
            obs_adj = observe_mnar_posttreatment(true_adj, z_int, rng)
        else:
            obs_adj = obs_adj_fixed
        obs_n2 = two_hop(obs_adj)
        mean_obs_deg += float(np.mean([len(a) for a in obs_adj]))

        y = np.empty(n, dtype=np.float64)
        for i in range(n):
            f1 = float(z_int[true_adj[i]].mean()) if len(true_adj[i]) else 0.0
            f2 = float(z_int[true_n2[i]].mean()) if len(true_n2[i]) else 0.0
            y[i] = (
                alpha
                + beta_x * x[i]
                + (tau + tau_x * x[i]) * z[i]
                + gamma1 * f1
                + gamma2 * f2
                + rng.normal(0.0, sigma)
            )
        lim = lim_imputed_1hop(y, z, x, obs_adj, obs_n2, k=k)
        lim_e.append(lim["estimate"])
        lim_h.append(lim["halfwidth"])
        hard = hajek_hard(y, z_int, obs_adj)
        if hard is not None:
            haj_e.append(hard["estimate"])
            haj_h.append(hard["halfwidth"])
    mean_obs_deg /= max(n_draws, 1)

    results = [
        summarize("lim_imputed_1hop", lim_e, lim_h, truth),
        summarize("hajek_hard_observed", haj_e, haj_h, truth),
    ]
    return {
        "regime": regime,
        "n_nodes": n,
        "n_draws": n_draws,
        "seed": seed,
        "edge_observability_nominal": p_obs,
        "missingness": missingness,
        "gamma_1hop": gamma1,
        "gamma_2hop": gamma2,
        "k_design": k,
        "mean_observed_degree": round(mean_obs_deg, 4),
        "true_tte": round(truth, 6),
        "estimators": results,
        "primary_pass": results[0]["pass_coverage_band_0.94_0.96"],
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--draws", type=int, default=5000)
    ap.add_argument("--n", type=int, default=300)
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args()
    draws = 250 if args.quick else args.draws

    t0 = time.time()
    regimes = [
        run_regime("R1_oracle_1hop", n=args.n, n_draws=draws, seed=2026113021,
                   p_obs=1.0, gamma1=1.8, gamma2=0.0, missingness="none"),
        run_regime("R2_mcar50_1hop", n=args.n, n_draws=draws, seed=2026113022,
                   p_obs=0.5, gamma1=1.8, gamma2=0.0, missingness="mcar"),
        run_regime("R3_mcar50_2hop", n=args.n, n_draws=draws, seed=2026113023,
                   p_obs=0.5, gamma1=1.8, gamma2=1.2, missingness="mcar"),
        run_regime("R4_mnar_posttreat_1hop", n=args.n, n_draws=draws, seed=2026113024,
                   p_obs=0.5, gamma1=1.8, gamma2=0.0, missingness="mnar_posttreat"),
    ]
    elapsed = time.time() - t0

    primary_coverages = {
        reg["regime"]: next(e["ci95_coverage"] for e in reg["estimators"] if e["estimator"] == "lim_imputed_1hop")
        for reg in regimes
    }
    primary_bias = {
        reg["regime"]: next(e["bias"] for e in reg["estimators"] if e["estimator"] == "lim_imputed_1hop")
        for reg in regimes
    }
    all_pass = all(PASS_LO <= c <= PASS_HI for c in primary_coverages.values())

    report = {
        "problem_id": "ECON-0001",
        "primary_estimator": "lim_imputed_1hop",
        "catalog_metric": (
            "Formal consistency proof + empirical 95% CI coverage in [0.94, 0.96] "
            "across 10,000 deterministic Monte Carlo draws"
        ),
        "draws_per_regime": draws,
        "n_nodes": args.n,
        "elapsed_seconds": round(elapsed, 2),
        "pass_band": [PASS_LO, PASS_HI],
        "primary_coverages": primary_coverages,
        "primary_bias": primary_bias,
        "primary_passes_all_regimes": all_pass,
        "regimes": regimes,
        "asymptotic_sketch": {
            "identification": (
                "Bernoulli(p) treatment; MCAR edge retention on a k-regular graph with known k; "
                "potential outcomes linear in own treatment and the true 1-hop neighbor treatment "
                "mean (covariate-linear HTE). Then M1_imp = (d_obs M_obs+(k-d_obs)p)/k equals the "
                "conditional expectation of the true neighbor mean given the observed neighborhood "
                "and treatments, so OLS recovers (τ̄, γ1) and the TTE contrast τ̄+γ1."
            ),
            "inference": (
                "Network-robust sandwich with observed distance-2 dependency neighborhood and HC1 "
                "inflation. Under correct 1-hop LIM + MCAR, coverage approaches the nominal 95% "
                "level in large samples; finite-sample coverage here is reported empirically."
            ),
            "breaks_when": [
                "γ2≠0 (2-hop / longer spillover): omitted-variable bias of order γ2; coverage → 0.",
                "Post-treatment nomination MNAR (edge observation depends on Z): M_obs is a "
                "treatment-selected subsample of neighbors, so M1_imp is biased for M1_true.",
                "Unknown / unbounded degree without a consistent estimator of k.",
                "Nonlinear exposure mappings (thresholds, saturations).",
            ],
            "formal_proof_status": "structured sketch only — not Lean-checked; does not claim the formal half of the bounty",
        },
        "verdict": (
            "PASS_PRIMARY_ALL_REGIMES"
            if all_pass
            else "FAIL — lim_imputed_1hop does not achieve [0.94,0.96] coverage on every regime"
        ),
    }

    out = pathlib.Path(__file__).resolve().parent / "mc_results.json"
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(f"draws={draws} n={args.n} elapsed_s={elapsed:.1f}")
    print(f"{'regime':<26} {'lim_cov':>8} {'lim_bias':>9} {'haj_cov':>8} {'truth':>8}")
    for reg in regimes:
        row = {e["estimator"]: e for e in reg["estimators"]}
        print(
            f"{reg['regime']:<26} {row['lim_imputed_1hop']['ci95_coverage']:>8.3f} "
            f"{row['lim_imputed_1hop']['bias']:>+9.3f} {row['hajek_hard_observed']['ci95_coverage']:>8.3f} "
            f"{reg['true_tte']:>8.3f}"
        )
    print("primary_coverages:", primary_coverages)
    print("verdict:", report["verdict"])
    print("wrote", out)
    return 0 if all_pass else 2


if __name__ == "__main__":
    raise SystemExit(main())

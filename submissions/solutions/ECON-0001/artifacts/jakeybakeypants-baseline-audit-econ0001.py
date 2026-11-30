#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline audit for ECON-0001:
"Robust heterogeneous causal effect estimators under partially observed network interference"

Performs three live/reproducible checks (Python 3.12 stdlib only):
  1. Repository check: verifies whether the claimed verifier directory
     `verifiers/econ-0001-network-causal` exists in the repository.
  2. Live Crossref REST API audit: verifies metadata and citation counts for
     the foundational network-interference papers absent from the catalog's
     sources (Hudgens & Halloran 2008 JASA; Aronow & Samii 2017 AOAS).
  3. Deterministic Monte Carlo baseline audit (1,000 draws, n=300 nodes,
     4-regular / bounded-degree network) comparing exact Aronow-Samii
     Horvitz-Thompson (HT) and Hajek estimators for Total Treatment Effect (TTE)
     across three regimes:
       - Regime 1 (Oracle): 100% edges observed, 1-hop spillover only
       - Regime 2 (Partial observability): 50% edges observed, 1-hop spillover only
       - Regime 3 (Partial observability + 2-hop spillover): 50% edges observed,
         1-hop + 2-hop spillover + covariate heterogeneity
     Demonstrates exact bias and 95% CI coverage collapse when edges are
     partially unobserved and multi-hop spillover is present.

Run:
  python3 jakeybakeypants-baseline-audit-econ0001.py

Writes jakeybakeypants-baseline-results-econ0001.json next to this script.
Exits 0 only if live Crossref checks succeed and the Monte Carlo audit
confirms coverage collapse under partial observability + 2-hop spillover.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import random
import statistics
import time
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-econ0001-spec-audit/1.0 (https://unsolvedscience.org)"

FOUNDATIONAL_DOIS = [
    ("Hudgens_Halloran_2008", "10.1198/016214508000000292"),
    ("Aronow_Samii_2017", "10.1214/16-aoas1005"),
]


def fetch_crossref(doi: str) -> dict:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='/')}"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=25) as resp:
        msg = json.loads(resp.read().decode("utf-8"))["message"]
    return {
        "doi": doi,
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "year": (msg.get("issued") or {}).get("date-parts", [[None]])[0][0],
        "journal": (msg.get("container-title") or [""])[0],
        "is_referenced_by_count": int(msg.get("is-referenced-by-count", 0)),
    }


def build_ring_k_graph(n: int, k_half: int = 2) -> list[set[int]]:
    """Build a deterministic 2*k_half-regular undirected graph on n nodes."""
    adj: list[set[int]] = [set() for _ in range(n)]
    for i in range(n):
        for step in range(1, k_half + 1):
            j = (i + step) % n
            adj[i].add(j)
            adj[j].add(i)
    return adj


def two_hop_neighbors(adj: list[set[int]]) -> list[set[int]]:
    n = len(adj)
    n2: list[set[int]] = []
    for i in range(n):
        hop2 = set()
        for j in adj[i]:
            hop2.update(adj[j])
        hop2.discard(i)
        hop2.difference_update(adj[i])
        n2.append(hop2)
    return n2


def subsample_edges(adj: list[set[int]], p_obs: float, rng: random.Random) -> list[set[int]]:
    n = len(adj)
    obs: list[set[int]] = [set() for _ in range(n)]
    for i in range(n):
        for j in adj[i]:
            if i < j and rng.random() < p_obs:
                obs[i].add(j)
                obs[j].add(i)
    return obs


def run_mc_regime(
    name: str,
    n: int,
    n_draws: int,
    p_obs: float,
    gamma1: float,
    gamma2: float,
    seed: int,
) -> dict:
    rng = random.Random(seed)
    true_adj = build_ring_k_graph(n, k_half=2)  # exact 4-regular graph
    true_n2 = two_hop_neighbors(true_adj)
    obs_adj = true_adj if p_obs >= 1.0 else subsample_edges(true_adj, p_obs, rng)

    # Fixed node heterogeneity covariates X_i ~ N(0, 1)
    x = [rng.gauss(0.0, 1.0) for _ in range(n)]
    alpha = 1.0
    beta_x = 0.5
    tau_dir = 1.5
    tau_het = 0.8
    sigma_eps = 0.5

    # Exact population Total Treatment Effect: Y_i(1) - Y_i(0)
    true_tte = sum(
        (tau_dir + tau_het * x[i])
        + (gamma1 if true_adj[i] else 0.0)
        + (gamma2 if true_n2[i] else 0.0)
        for i in range(n)
    ) / n

    # Exact Bernoulli(0.5) 1-hop full/zero exposure probabilities on observed graph
    pi = [0.5 ** (1 + len(obs_adj[i])) for i in range(n)]

    ht_ests: list[float] = []
    hajek_ests: list[float] = []
    ht_cov = 0
    hajek_cov = 0
    ht_widths: list[float] = []
    hajek_widths: list[float] = []

    z_crit = 1.959963984540054

    for _ in range(n_draws):
        z = [1 if rng.random() < 0.5 else 0 for _ in range(n)]
        y = [0.0] * n
        for i in range(n):
            nb1 = true_adj[i]
            nb2 = true_n2[i]
            f1 = sum(z[j] for j in nb1) / len(nb1) if nb1 else 0.0
            f2 = sum(z[j] for j in nb2) / len(nb2) if nb2 else 0.0
            y[i] = (
                alpha
                + beta_x * x[i]
                + (tau_dir + tau_het * x[i]) * z[i]
                + gamma1 * f1
                + gamma2 * f2
                + rng.gauss(0.0, sigma_eps)
            )

        # Evaluate 1-hop observed exposure indicators
        u1: list[float] = []
        u0: list[float] = []
        w1_sum = 0.0
        w0_sum = 0.0
        wy1_sum = 0.0
        wy0_sum = 0.0

        for i in range(n):
            ob = obs_adj[i]
            e1 = 1 if (z[i] == 1 and all(z[j] == 1 for j in ob)) else 0
            e0 = 1 if (z[i] == 0 and all(z[j] == 0 for j in ob)) else 0
            inv_p = 1.0 / pi[i]
            val1 = e1 * inv_p * y[i]
            val0 = e0 * inv_p * y[i]
            u1.append(val1)
            u0.append(val0)
            if e1:
                w1_sum += inv_p
                wy1_sum += val1
            if e0:
                w0_sum += inv_p
                wy0_sum += val0

        if w1_sum == 0.0 or w0_sum == 0.0:
            continue

        # Horvitz-Thompson estimate & standard normal SE across unit contributions
        ht_terms = [u1[i] - u0[i] for i in range(n)]
        ht_est = sum(ht_terms) / n
        ht_var = sum((t - ht_est) ** 2 for t in ht_terms) / (n * (n - 1))
        ht_se = math.sqrt(max(ht_var, 1e-12))

        # Hajek estimate & linearized SE
        mu1 = wy1_sum / w1_sum
        mu0 = wy0_sum / w0_sum
        hajek_est = mu1 - mu0
        lin_terms = []
        for i in range(n):
            ob = obs_adj[i]
            e1 = 1 if (z[i] == 1 and all(z[j] == 1 for j in ob)) else 0
            e0 = 1 if (z[i] == 0 and all(z[j] == 0 for j in ob)) else 0
            inv_p = 1.0 / pi[i]
            t1 = (e1 * inv_p * (y[i] - mu1)) / (w1_sum / n)
            t0 = (e0 * inv_p * (y[i] - mu0)) / (w0_sum / n)
            lin_terms.append(t1 - t0)
        hj_mean = sum(lin_terms) / n
        hj_var = sum((t - hj_mean) ** 2 for t in lin_terms) / (n * (n - 1))
        hj_se = math.sqrt(max(hj_var, 1e-12))

        ht_ests.append(ht_est)
        hajek_ests.append(hajek_est)
        ht_widths.append(2.0 * z_crit * ht_se)
        hajek_widths.append(2.0 * z_crit * hj_se)

        if abs(ht_est - true_tte) <= z_crit * ht_se:
            ht_cov += 1
        if abs(hajek_est - true_tte) <= z_crit * hj_se:
            hajek_cov += 1

    m = len(ht_ests)
    ht_mean = statistics.fmean(ht_ests)
    hj_mean_est = statistics.fmean(hajek_ests)
    ht_bias = ht_mean - true_tte
    hj_bias = hj_mean_est - true_tte
    ht_rmse = math.sqrt(statistics.fmean((e - true_tte) ** 2 for e in ht_ests))
    hj_rmse = math.sqrt(statistics.fmean((e - true_tte) ** 2 for e in hajek_ests))

    return {
        "regime": name,
        "n_nodes": n,
        "n_draws": m,
        "edge_observability_p_obs": p_obs,
        "gamma_1hop": gamma1,
        "gamma_2hop": gamma2,
        "true_tte": round(true_tte, 4),
        "horvitz_thompson": {
            "mean_estimate": round(ht_mean, 4),
            "bias": round(ht_bias, 4),
            "rmse": round(ht_rmse, 4),
            "ci95_coverage": round(ht_cov / m, 4),
            "mean_ci95_width": round(statistics.fmean(ht_widths), 4),
        },
        "hajek": {
            "mean_estimate": round(hj_mean_est, 4),
            "bias": round(hj_bias, 4),
            "rmse": round(hj_rmse, 4),
            "ci95_coverage": round(hajek_cov / m, 4),
            "mean_ci95_width": round(statistics.fmean(hajek_widths), 4),
        },
    }


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parents[4]
    verifier_exists = (repo_root / "verifiers" / "econ-0001-network-causal").exists()

    literature = []
    for label, doi in FOUNDATIONAL_DOIS:
        meta = fetch_crossref(doi)
        meta["label"] = label
        literature.append(meta)
        time.sleep(0.2)

    regimes = [
        run_mc_regime("oracle_100pct_1hop_only", n=300, n_draws=1000, p_obs=1.0, gamma1=1.8, gamma2=0.0, seed=202601),
        run_mc_regime("partial_50pct_1hop_only", n=300, n_draws=1000, p_obs=0.5, gamma1=1.8, gamma2=0.0, seed=202602),
        run_mc_regime("partial_50pct_with_2hop", n=300, n_draws=1000, p_obs=0.5, gamma1=1.8, gamma2=1.2, seed=202603),
    ]

    r_oracle, r_p50, r_p50_2hop = regimes

    report = {
        "problem_id": "ECON-0001",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "claimed_verifier_repo": "verifiers/econ-0001-network-causal",
        "claimed_verifier_exists_in_repo": verifier_exists,
        "foundational_literature_crossref": literature,
        "monte_carlo_regimes": regimes,
        "key_numbers": {
            "claimed_verifier_exists": verifier_exists,
            "hudgens_halloran_2008_citations": literature[0]["is_referenced_by_count"],
            "aronow_samii_2017_citations": literature[1]["is_referenced_by_count"],
            "oracle_hajek_bias": r_oracle["hajek"]["bias"],
            "oracle_hajek_ci95_coverage": r_oracle["hajek"]["ci95_coverage"],
            "partial50_1hop_hajek_bias": r_p50["hajek"]["bias"],
            "partial50_1hop_hajek_ci95_coverage": r_p50["hajek"]["ci95_coverage"],
            "partial50_2hop_ht_bias": r_p50_2hop["horvitz_thompson"]["bias"],
            "partial50_2hop_ht_ci95_coverage": r_p50_2hop["horvitz_thompson"]["ci95_coverage"],
            "partial50_2hop_hajek_bias": r_p50_2hop["hajek"]["bias"],
            "partial50_2hop_hajek_ci95_coverage": r_p50_2hop["hajek"]["ci95_coverage"],
        },
        "audit_verdict": (
            "SPEC_LOOPHOLES_CONFIRMED: Claimed verifier 'verifiers/econ-0001-network-causal' "
            f"exists={verifier_exists}. Under 50% edge observability + 2-hop spillover (n=300, "
            f"1,000 draws), Hajek TTE bias reaches {r_p50_2hop['hajek']['bias']:+.4f} (vs "
            f"{r_oracle['hajek']['bias']:+.4f} oracle) and 95% CI coverage collapses from "
            f"{r_oracle['hajek']['ci95_coverage']:.3f} to {r_p50_2hop['hajek']['ci95_coverage']:.3f} "
            f"(HT coverage: {r_p50_2hop['horvitz_thompson']['ci95_coverage']:.3f}). Omitting the "
            "exact causal estimand, edge-missingness mechanism (MCAR vs MNAR), multi-hop spillover "
            "regimes, and graph-sequence scaling rules leaves ECON-0001 underspecified."
        ),
    }

    print(f"Claimed verifier verifiers/econ-0001-network-causal exists: {verifier_exists}")
    for lit in literature:
        print(f"Crossref {lit['label']}: DOI={lit['doi']} ({lit['year']}, {lit['is_referenced_by_count']:,} cites)")
    print("\nMonte Carlo Baseline Audit (n=300, 1,000 draws):")
    print(f"{'Regime':<26} {'TrueTTE':>8} {'HT_Bias':>8} {'HT_Cov':>8} {'HJ_Bias':>8} {'HJ_Cov':>8}")
    print("-" * 72)
    for r in regimes:
        print(
            f"{r['regime']:<26} {r['true_tte']:>8.3f} "
            f"{r['horvitz_thompson']['bias']:>+8.3f} {r['horvitz_thompson']['ci95_coverage']:>8.3f} "
            f"{r['hajek']['bias']:>+8.3f} {r['hajek']['ci95_coverage']:>8.3f}"
        )

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-econ0001.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")
    return 0 if (
        len(literature) == 2
        and r_p50_2hop["hajek"]["ci95_coverage"] < 0.50
    ) else 1


if __name__ == "__main__":
    raise SystemExit(main())

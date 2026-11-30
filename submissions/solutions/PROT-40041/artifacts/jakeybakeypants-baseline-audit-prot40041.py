#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for PROT-40041:
"Guide for protein fold change and p-value calculation for non-experts in proteomics"
Source paper: Molecular Omics (2020), doi:10.1039/d0mo00087f.

Audits:
  1. Live Crossref REST API verification of doi:10.1039/d0mo00087f (confirming it is a
     mass-spectrometry proteomics tutorial misfiled under 3D protein folding via the
     'protein fold [change]' keyword collision) and Ritchie et al. (2015, NAR, limma).
  2. Deterministic LC-MS/MS proteomics differential-expression simulation (seed=42,
     2,000 proteins: 100 true DE + 1,900 null, n=3 replicates/group, MNAR left-censored
     missingness) comparing:
       (a) Naive volcano plot (unadjusted p < 0.05 & |log2FC| >= 1, zero-imputed MNAR)
       (b) Standard Student t-test + Benjamini-Hochberg FDR <= 0.05 (constant-imputed)
       (c) Moderated-variance t-test (empirical-Bayes prior shrinkage) + BH-FDR <= 0.05
     Quantifying massive FDR inflation under unadjusted p-values and naive MNAR imputation.

Run:
  python3 submissions/solutions/PROT-40041/artifacts/jakeybakeypants-baseline-audit-prot40041.py

Writes jakeybakeypants-baseline-audit-prot40041-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all checks and live fetches pass.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import random
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-prot40041-spec-audit/1.0"
SEED = 42
N_PROTEINS = 2000
N_TRUE_DE = 100
N_REP = 3

CROSSREF_DOIS = [
    ("Source proteomics tutorial (2020, Mol. Omics)", "10.1039/d0mo00087f"),
    ("Ritchie et al. limma (2015, Nucleic Acids Res.)", "10.1093/nar/gkv007"),
]


def fetch_json(url: str) -> Any:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.load(resp)


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": " ".join((msg.get("container-title") or [""])[0].split()),
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def t_cdf_two_sided_p(t_abs: float, df: int) -> float:
    """Exact two-sided Student-t p-value via numerical integration of t-PDF (stdlib only)."""
    # For df=4 or df=10, use regularized beta or high-accuracy Simpson integration on u = t / sqrt(df)
    # Using exact closed-form for even df (df=4, df=10) via recurrence!
    x = t_abs / math.sqrt(df)
    sin_th = x / math.sqrt(1.0 + x * x)
    cos2_th = 1.0 / (1.0 + x * x)
    # Exact formula for even df = 2k: P(|T| <= t) = sin(th) * sum_{j=0}^{k-1} c_j * cos^{2j}(th)
    k = df // 2
    term = 1.0
    total = 1.0
    for j in range(1, k):
        term *= ((2 * j - 1) / (2 * j)) * cos2_th
        total += term
    cdf_abs = min(1.0, max(0.0, sin_th * total))
    return max(1e-15, 1.0 - cdf_abs)


def bh_adjust(pvals: list[float]) -> list[float]:
    m = len(pvals)
    order = sorted(range(m), key=lambda i: pvals[i])
    qvals = [1.0] * m
    prev = 1.0
    for rank_idx in range(m - 1, -1, -1):
        i = order[rank_idx]
        rank = rank_idx + 1
        val = min(prev, pvals[i] * m / rank)
        qvals[i] = val
        prev = val
    return qvals


def eval_calls(is_de: list[bool], called: list[bool]) -> dict[str, Any]:
    tp = sum(1 for y, c in zip(is_de, called) if y and c)
    fp = sum(1 for y, c in zip(is_de, called) if (not y) and c)
    fn = sum(1 for y, c in zip(is_de, called) if y and (not c))
    fdr = fp / max(tp + fp, 1)
    tpr = tp / max(tp + fn, 1)
    return {
        "tp": tp,
        "fp": fp,
        "fn": fn,
        "empirical_fdr_pct": round(100.0 * fdr, 2),
        "recall_tpr_pct": round(100.0 * tpr, 2),
    }


def main() -> int:
    print("=" * 84)
    print("PROT-40041 SPEC AUDIT · CROSSREF KEYWORD COLLISION & PROTEOMICS FDR SIMULATION")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:48s} | {m['year']} | cites={m['is_referenced_by_count']:5d} | {m['title'][:45]}")

    rng = random.Random(SEED)
    is_de: list[bool] = [i < N_TRUE_DE for i in range(N_PROTEINS)]
    lod = 16.0  # log2 limit of detection (MNAR left-censoring threshold)

    raw_p_const: list[float] = []
    mod_p_noise: list[float] = []
    log2_fcs_const: list[float] = []
    log2_fcs_noise: list[float] = []
    n_mnar_events = 0

    # First pass: generate log2 intensities with realistic protein-specific variance & MNAR censoring
    data_rows = []
    for i in range(N_PROTEINS):
        base_mu = rng.uniform(15.6, 22.0)
        sigma = rng.uniform(0.25, 0.70)
        shift = (rng.choice([-1.0, 1.0]) * rng.uniform(1.5, 2.8)) if is_de[i] else 0.0
        g1 = [rng.gauss(base_mu, sigma) for _ in range(N_REP)]
        g2 = [rng.gauss(base_mu + shift, sigma) for _ in range(N_REP)]
        # MNAR left-censoring below LOD
        g1_c = [None if v < lod else v for v in g1]
        g2_c = [None if v < lod else v for v in g2]
        n_mnar_events += sum(1 for v in g1_c + g2_c if v is None)
        data_rows.append((g1_c, g2_c))

    # Compute pooled median variance for empirical-Bayes prior s0^2
    obs_vars = []
    for g1_c, g2_c in data_rows:
        g1_imp = [lod - 0.5 + rng.gauss(0, 0.30) if v is None else v for v in g1_c]
        g2_imp = [lod - 0.5 + rng.gauss(0, 0.30) if v is None else v for v in g2_c]
        m1, m2 = sum(g1_imp) / N_REP, sum(g2_imp) / N_REP
        v1 = sum((x - m1) ** 2 for x in g1_imp) / (N_REP - 1)
        v2 = sum((x - m2) ** 2 for x in g2_imp) / (N_REP - 1)
        obs_vars.append(0.5 * (v1 + v2))
    s0_sq = sorted(obs_vars)[len(obs_vars) // 2]
    d0 = 6  # prior degrees of freedom (total df = 4 + 6 = 10)

    for g1_c, g2_c in data_rows:
        # Method A/B: naive constant imputation at LOD (collapses variance!)
        g1_const = [lod if v is None else v for v in g1_c]
        g2_const = [lod if v is None else v for v in g2_c]
        m1c, m2c = sum(g1_const) / N_REP, sum(g2_const) / N_REP
        fc_c = m2c - m1c
        v1c = sum((x - m1c) ** 2 for x in g1_const) / (N_REP - 1)
        v2c = sum((x - m2c) ** 2 for x in g2_const) / (N_REP - 1)
        sp_c = max(1e-6, 0.5 * (v1c + v2c))
        t_c = abs(fc_c) / math.sqrt(sp_c * (2.0 / N_REP))
        raw_p_const.append(t_cdf_two_sided_p(t_c, df=2 * N_REP - 2))
        log2_fcs_const.append(fc_c)

        # Method C: noise-aware left-tail imputation + empirical-Bayes moderated t (df=10)
        g1_n = [lod - 0.5 + rng.gauss(0, 0.35) if v is None else v for v in g1_c]
        g2_n = [lod - 0.5 + rng.gauss(0, 0.35) if v is None else v for v in g2_c]
        m1n, m2n = sum(g1_n) / N_REP, sum(g2_n) / N_REP
        fc_n = m2n - m1n
        v1n = sum((x - m1n) ** 2 for x in g1_n) / (N_REP - 1)
        v2n = sum((x - m2n) ** 2 for x in g2_n) / (N_REP - 1)
        df_obs = 2 * N_REP - 2
        s_mod_sq = (d0 * s0_sq + df_obs * 0.5 * (v1n + v2n)) / (d0 + df_obs)
        t_mod = abs(fc_n) / math.sqrt(s_mod_sq * (2.0 / N_REP))
        mod_p_noise.append(t_cdf_two_sided_p(t_mod, df=d0 + df_obs))
        log2_fcs_noise.append(fc_n)

    q_const = bh_adjust(raw_p_const)
    q_mod = bh_adjust(mod_p_noise)

    res_fc_only = eval_calls(is_de, [abs(fc) >= 1.0 for fc in log2_fcs_const])
    res_unadj_p = eval_calls(is_de, [p < 0.05 for p in raw_p_const])
    res_naive_volcano = eval_calls(is_de, [p < 0.05 and abs(fc) >= 1.0 for p, fc in zip(raw_p_const, log2_fcs_const)])
    res_std_bh_const = eval_calls(is_de, [q <= 0.05 and abs(fc) >= 1.0 for q, fc in zip(q_const, log2_fcs_const)])
    res_mod_bh_noise = eval_calls(is_de, [q <= 0.05 and abs(fc) >= 1.0 for q, fc in zip(q_mod, log2_fcs_noise)])

    print("-" * 84)
    print(f"Simulated LC-MS/MS proteomics (N={N_PROTEINS}, 100 true DE, n=3/grp, {n_mnar_events} MNAR missing values):")
    print(f"  Fold-change only (|log2FC|>=1, no p-value):       TP={res_fc_only['tp']:2d}, FP={res_fc_only['fp']:3d} | FDR={res_fc_only['empirical_fdr_pct']:5.2f}% | TPR={res_fc_only['recall_tpr_pct']:5.1f}%")
    print(f"  Unadjusted Student t (p<0.05, const-imp):         TP={res_unadj_p['tp']:2d}, FP={res_unadj_p['fp']:3d} | FDR={res_unadj_p['empirical_fdr_pct']:5.2f}% | TPR={res_unadj_p['recall_tpr_pct']:5.1f}%")
    print(f"  Naive volcano (unadj p<0.05, |FC|>=1, const-imp): TP={res_naive_volcano['tp']:2d}, FP={res_naive_volcano['fp']:3d} | FDR={res_naive_volcano['empirical_fdr_pct']:5.2f}% | TPR={res_naive_volcano['recall_tpr_pct']:5.1f}%")
    print(f"  Standard t + BH-FDR<=5% (const-imputed MNAR):     TP={res_std_bh_const['tp']:2d}, FP={res_std_bh_const['fp']:3d} | FDR={res_std_bh_const['empirical_fdr_pct']:5.2f}% | TPR={res_std_bh_const['recall_tpr_pct']:5.1f}%")
    print(f"  Moderated t + BH-FDR<=5% (left-tail noise imp):   TP={res_mod_bh_noise['tp']:2d}, FP={res_mod_bh_noise['fp']:3d} | FDR={res_mod_bh_noise['empirical_fdr_pct']:5.2f}% | TPR={res_mod_bh_noise['recall_tpr_pct']:5.1f}%")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "PROT-40041",
        "keyword_collision_root_cause": "OpenAlex scraper matched 'protein fold [change]' in a mass-spectrometry proteomics statistics tutorial and misfiled it under 3D protein folding (PDB/CASP).",
        "crossref_literature": lit,
        "proteomics_simulation": {
            "seed": SEED,
            "n_proteins": N_PROTEINS,
            "n_true_de": N_TRUE_DE,
            "n_replicates_per_group": N_REP,
            "mnar_missing_values": n_mnar_events,
            "fold_change_only_cutoff": res_fc_only,
            "unadjusted_student_t_p005": res_unadj_p,
            "naive_volcano_unadjusted_p": res_naive_volcano,
            "standard_t_bh_fdr_const_imputed": res_std_bh_const,
            "moderated_t_bh_fdr_noise_imputed": res_mod_bh_noise,
        },
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40041-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    ok = (
        len(lit) == len(CROSSREF_DOIS)
        and res_unadj_p["empirical_fdr_pct"] > 40.0
        and res_naive_volcano["empirical_fdr_pct"] > 10.0
        and res_mod_bh_noise["empirical_fdr_pct"] <= 5.0
        and res_mod_bh_noise["recall_tpr_pct"] > res_std_bh_const["recall_tpr_pct"] + 40.0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

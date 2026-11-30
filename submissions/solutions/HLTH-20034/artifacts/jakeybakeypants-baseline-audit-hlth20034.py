#!/usr/bin/env python3
"""
Baseline simulation & bibliographic audit for HLTH-20034:
"Grand challenges in clinical decision support" (Sittig et al., J. Biomed.
Inform. 41(2):387-392, 2008 / online 2007, doi:10.1016/j.jbi.2007.09.003).

Zero-dependency Python 3.12 script that:
  1. Queries live Crossref REST API metadata for Sittig et al. (2007/2008)
     and Vickers & Elkin (2006, Decision Curve Analysis).
  2. Runs a deterministic fixed-seed (seed=20070903, N=2000 encounters per
     cohort) clinical alert-fatigue & prevalence-shift calibration simulation
     demonstrating that an identical high-AUROC (~0.90) CDS classifier:
       - Looks strong in a high-prevalence (25%) retrospective development cohort,
       - Retains the EXACT same ~0.90 AUROC under low-prevalence (1.5%) clinical
         deployment with uncalibrated prior/logit drift, yet triggers >90%
         false-positive / alert-override rates and STRICTLY NEGATIVE Decision-
         Curve Net Benefit (worse than no CDS alert at all!),
       - Recovers positive Net Benefit and low ECE only after explicit prior-odds
         recalibration, proving why AUROC-only evaluation is a severe loophole.

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/HLTH-20034/artifacts/jakeybakeypants-baseline-audit-hlth20034.py

Writes jakeybakeypants-baseline-audit-hlth20034-results.json alongside this script.
Exits 0 only if Crossref metadata resolves live and the simulation confirms the
>90% alert-override & negative-net-benefit failure mode under prevalence shift.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import random
import urllib.request

CROSSREF_URL = "https://api.crossref.org/works/{doi}"
USER_AGENT = "unsolved-science-hlth20034-spec-audit/1.0"

DOIS = [
    ("Sittig_2008_CDS_Grand_Challenges", "10.1016/j.jbi.2007.09.003"),
    ("Vickers_Elkin_2006_DCA", "10.1177/0272989X06295361"),
]

SEED = 20070903
N_ENCOUNTERS = 2000
SCORE_SEPARATION = 1.82  # Gaussian separation -> theoretical AUROC = Phi(1.82/sqrt(2)) ~ 0.901
DECISION_THRESHOLD = 0.20  # Clinical action threshold p_t = 20% (harm:benefit odds = 1:4)


def sigmoid(z: float) -> float:
    if z >= 0:
        return 1.0 / (1.0 + math.exp(-z))
    ez = math.exp(z)
    return ez / (1.0 + ez)


def logit(p: float) -> float:
    p = min(max(p, 1e-12), 1.0 - 1e-12)
    return math.log(p / (1.0 - p))


def compute_auroc(labels: list[int], scores: list[float]) -> float:
    """Exact rank-based AUROC (Mann-Whitney U statistic)."""
    paired = sorted(zip(scores, labels), key=lambda x: x[0])
    n_pos = sum(labels)
    n_neg = len(labels) - n_pos
    if n_pos == 0 or n_neg == 0:
        return 0.0
    rank_sum_pos = 0.0
    for idx, (_, y) in enumerate(paired, start=1):
        if y == 1:
            rank_sum_pos += idx
    return (rank_sum_pos - n_pos * (n_pos + 1) / 2.0) / (n_pos * n_neg)


def compute_ece(labels: list[int], probs: list[float], n_bins: int = 10) -> float:
    """Expected Calibration Error across equal-width probability bins."""
    n = len(labels)
    ece = 0.0
    for b in range(n_bins):
        lo = b / n_bins
        hi = (b + 1) / n_bins
        idxs = [
            i for i, p in enumerate(probs)
            if (lo <= p < hi) or (b == n_bins - 1 and p == 1.0)
        ]
        if not idxs:
            continue
        acc = sum(labels[i] for i in idxs) / len(idxs)
        conf = sum(probs[i] for i in idxs) / len(idxs)
        ece += (len(idxs) / n) * abs(acc - conf)
    return ece


def evaluate_cohort(
    name: str,
    labels: list[int],
    probs: list[float],
    threshold: float,
) -> dict:
    n = len(labels)
    n_pos = sum(labels)
    auroc = compute_auroc(labels, probs)
    ece = compute_ece(labels, probs, n_bins=10)
    brier = sum((p - y) ** 2 for y, p in zip(labels, probs)) / n

    tp = sum(1 for y, p in zip(labels, probs) if y == 1 and p >= threshold)
    fp = sum(1 for y, p in zip(labels, probs) if y == 0 and p >= threshold)
    fn = sum(1 for y, p in zip(labels, probs) if y == 1 and p < threshold)
    tn = sum(1 for y, p in zip(labels, probs) if y == 0 and p < threshold)

    alerts = tp + fp
    ppv = (tp / alerts) if alerts > 0 else 0.0
    fdr_override_rate = (fp / alerts) if alerts > 0 else 0.0
    sensitivity = (tp / n_pos) if n_pos > 0 else 0.0
    specificity = (tn / (tn + fp)) if (tn + fp) > 0 else 0.0
    # Vickers & Elkin (2006) Decision-Curve Net Benefit at threshold p_t
    net_benefit = (tp / n) - (fp / n) * (threshold / (1.0 - threshold))
    # Treat-all baseline net benefit
    prev = n_pos / n
    nb_treat_all = prev - (1.0 - prev) * (threshold / (1.0 - threshold))

    return {
        "scenario": name,
        "n_encounters": n,
        "prevalence": round(prev, 4),
        "threshold_pt": threshold,
        "auroc": round(auroc, 4),
        "brier_score": round(brier, 4),
        "ece_10bin": round(ece, 4),
        "alerts_fired": alerts,
        "alert_rate_pct": round(100.0 * alerts / n, 2),
        "true_positives": tp,
        "false_positives": fp,
        "sensitivity": round(sensitivity, 4),
        "specificity": round(specificity, 4),
        "ppv_pct": round(100.0 * ppv, 2),
        "false_alert_override_rate_pct": round(100.0 * fdr_override_rate, 2),
        "decision_curve_net_benefit": round(net_benefit, 5),
        "treat_all_net_benefit": round(nb_treat_all, 5),
        "beats_treat_none_baseline": net_benefit > 0.0,
    }


def fetch_crossref(doi: str) -> dict:
    req = urllib.request.Request(
        CROSSREF_URL.format(doi=doi), headers={"User-Agent": USER_AGENT}
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        msg = json.load(resp)["message"]
    title = (msg.get("title") or [""])[0]
    pub = msg.get("published") or msg.get("published-print") or msg.get("issued") or {}
    year = (pub.get("date-parts") or [[None]])[0][0]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])[:5]
    ]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": title,
        "year": year,
        "authors": authors,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def main() -> int:
    print("HLTH-20034 CDS Alert-Fatigue & Calibration-Drift Baseline Audit")
    print("=" * 86)

    rng = random.Random(SEED)

    # Exact Bayes-optimal log-likelihood ratio for unit-variance Gaussians N(0,1) vs N(d,1):
    # log(p(x|1)/p(x|0)) = d * x - 0.5 * d^2
    d = SCORE_SEPARATION

    def generate_cohort(prevalence: float) -> tuple[list[int], list[float]]:
        labels = [1 if rng.random() < prevalence else 0 for _ in range(N_ENCOUNTERS)]
        xs = [rng.gauss(d if y == 1 else 0.0, 1.0) for y in labels]
        return labels, xs

    # Scenario 1: Retrospective development cohort (prevalence = 25%, calibrated)
    p_dev = 0.25
    y_dev, x_dev = generate_cohort(p_dev)
    probs_dev = [sigmoid(d * x - 0.5 * d * d + logit(p_dev)) for x in x_dev]
    s1 = evaluate_cohort("retrospective_dev_calibrated_25pct", y_dev, probs_dev, DECISION_THRESHOLD)

    # Scenario 2: Low-prevalence live deployment (1.5%) using UNRECALIBRATED dev model + 0.35 logit drift
    p_dep = 0.015
    y_dep, x_dep = generate_cohort(p_dep)
    probs_uncal = [sigmoid(d * x - 0.5 * d * d + logit(p_dev) + 0.35) for x in x_dep]
    s2 = evaluate_cohort("deployment_uncalibrated_drift_1p5pct", y_dep, probs_uncal, DECISION_THRESHOLD)

    # Scenario 3: Same deployment encounters after prior-odds Bayesian recalibration
    probs_recal = [sigmoid(d * x - 0.5 * d * d + logit(p_dep)) for x in x_dep]
    s3 = evaluate_cohort("deployment_recalibrated_1p5pct", y_dep, probs_recal, DECISION_THRESHOLD)

    scenarios = [s1, s2, s3]
    for s in scenarios:
        print(
            f"{s['scenario']:38s} | prev={s['prevalence']*100:4.1f}% | AUROC={s['auroc']:.3f} "
            f"| ECE={s['ece_10bin']:.3f} | alerts={s['alerts_fired']:4d} "
            f"| override={s['false_alert_override_rate_pct']:5.1f}% | NB={s['decision_curve_net_benefit']:+.5f}"
        )

    print("-" * 86)
    lit = {}
    for key, doi in DOIS:
        info = fetch_crossref(doi)
        lit[key] = info
        print(f"Crossref {doi} ({info['year']}, cites={info['citation_count_crossref']}): {info['title'][:64]}")

    summary = {
        "n_encounters_per_cohort": N_ENCOUNTERS,
        "seed": SEED,
        "decision_threshold_pt": DECISION_THRESHOLD,
        "dev_auroc": s1["auroc"],
        "deployment_uncalibrated_auroc": s2["auroc"],
        "deployment_uncalibrated_ece": s2["ece_10bin"],
        "deployment_uncalibrated_override_rate_pct": s2["false_alert_override_rate_pct"],
        "deployment_uncalibrated_net_benefit": s2["decision_curve_net_benefit"],
        "deployment_recalibrated_ece": s3["ece_10bin"],
        "deployment_recalibrated_override_rate_pct": s3["false_alert_override_rate_pct"],
        "deployment_recalibrated_net_benefit": s3["decision_curve_net_benefit"],
        "high_auroc_fails_clinical_utility_under_shift": (
            s2["auroc"] >= 0.85
            and s2["false_alert_override_rate_pct"] > 90.0
            and s2["decision_curve_net_benefit"] < 0.0
        ),
        "recalibration_restores_positive_net_benefit": s3["decision_curve_net_benefit"] > 0.0,
        "crossref_records_verified": len(lit),
    }

    report = {
        "problem_id": "HLTH-20034",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "simulation_scenarios": scenarios,
        "crossref_literature_baseline": lit,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20034-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 86)
    print(
        f"Uncalibrated deployment: AUROC={s2['auroc']:.3f} (>=0.85), yet override rate={s2['false_alert_override_rate_pct']:.1f}% (>90%) "
        f"and Net Benefit={s2['decision_curve_net_benefit']:+.5f} (<0, worse than no CDS)."
    )
    print(
        f"Recalibrated deployment: AUROC={s3['auroc']:.3f}, ECE={s3['ece_10bin']:.3f}, "
        f"override rate={s3['false_alert_override_rate_pct']:.1f}%, Net Benefit={s3['decision_curve_net_benefit']:+.5f} (>0)."
    )
    print(f"Wrote {out_path}")
    ok = (
        len(lit) == len(DOIS)
        and summary["high_auroc_fails_clinical_utility_under_shift"]
        and summary["recalibration_restores_positive_net_benefit"]
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

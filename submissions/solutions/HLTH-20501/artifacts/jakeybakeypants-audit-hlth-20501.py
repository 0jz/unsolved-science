#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20501 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & subfield alignment via Crossref and OpenAlex APIs
   (doi:10.3389/fdgth.2022.958284).
2. ClinicalTrials.gov v2 REST API audit contrasting broad clinical AI monitoring
   registrations against prospective trials explicitly evaluating dataset/concept drift,
   calibration surveillance, or post-deployment model updating.
3. Deterministic clinical calibration-drift loophole check (pure Python 3.12 stdlib):
   demonstrates exact invariance of AUROC under monotonic logit calibration shift
   while calibration-in-the-large, Brier score, ECE, and clinical Net Benefit collapse.
"""
from __future__ import annotations

import datetime
import json
import math
import random
import sys
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.3389/fdgth.2022.958284"
HEADERS = {"User-Agent": "unsolved-science-spec-audit/1.0 (HLTH-20501)"}


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_provenance() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(DOI)}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    primary_topic = oa.get("primary_topic") or {}
    return {
        "doi": DOI,
        "title": (cr.get("title") or [None])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [None])[0],
        "volume": cr.get("volume"),
        "article_number": cr.get("article-number"),
        "published_date_parts": (cr.get("published-print") or cr.get("published-online") or {}).get("date-parts"),
        "crossref_type": cr.get("type"),
        "crossref_citations": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "openalex_primary_topic_id": (primary_topic.get("id") or "").rsplit("/", 1)[-1],
        "openalex_primary_topic_name": primary_topic.get("display_name"),
        "openalex_primary_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "openalex_all_subfields": [
            (t.get("subfield") or {}).get("display_name") for t in oa.get("topics", [])
        ],
        "openalex_cited_by_count": oa.get("cited_by_count"),
    }


def query_clinical_trials(expr: str) -> dict:
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.term="
        + urllib.parse.quote(expr)
        + "&pageSize=100&countTotal=true"
    )
    data = fetch_json(url)
    studies = data.get("studies", [])
    status_counts: Counter[str] = Counter()
    study_types: Counter[str] = Counter()
    has_results_count = 0
    for s in studies:
        ps = s.get("protocolSection", {})
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        stype = ps.get("designModule", {}).get("studyType", "UNKNOWN")
        status_counts[status] += 1
        study_types[stype] += 1
        if s.get("hasResults"):
            has_results_count += 1
    return {
        "query": expr,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "study_types": dict(sorted(study_types.items())),
        "studies_with_posted_results_in_page": has_results_count,
    }


def _sigmoid(x: float) -> float:
    return 1.0 / (1.0 + math.exp(-x))


def _metrics(probs: list[float], labels: list[int], threshold: float = 0.20) -> dict:
    n = len(labels)
    pos = [p for p, y in zip(probs, labels) if y == 1]
    neg = [p for p, y in zip(probs, labels) if y == 0]
    wins = 0.0
    for p1 in pos:
        for p0 in neg:
            if p1 > p0:
                wins += 1.0
            elif p1 == p0:
                wins += 0.5
    auroc = wins / (len(pos) * len(neg))
    brier = sum((p - y) ** 2 for p, y in zip(probs, labels)) / n
    mean_pred = sum(probs) / n
    prevalence = sum(labels) / n

    # 10-bin Expected Calibration Error (ECE)
    ece = 0.0
    for b in range(10):
        lo, hi = b / 10.0, (b + 1) / 10.0
        idx = [i for i, p in enumerate(probs) if (lo <= p < hi or (b == 9 and p == 1.0))]
        if idx:
            acc = sum(labels[i] for i in idx) / len(idx)
            conf = sum(probs[i] for i in idx) / len(idx)
            ece += (len(idx) / n) * abs(acc - conf)

    tp = sum(1 for p, y in zip(probs, labels) if p >= threshold and y == 1)
    fp = sum(1 for p, y in zip(probs, labels) if p >= threshold and y == 0)
    net_benefit = (tp / n) - (fp / n) * (threshold / (1.0 - threshold))
    return {
        "auroc": round(auroc, 4),
        "prevalence": round(prevalence, 4),
        "mean_predicted_risk": round(mean_pred, 4),
        "calibration_in_the_large_diff": round(mean_pred - prevalence, 4),
        "brier_score": round(brier, 4),
        "ece_10bin": round(ece, 4),
        "net_benefit_at_20pct": round(net_benefit, 4),
        "alert_rate_at_20pct": round((tp + fp) / n, 4),
    }


def deterministic_calibration_loophole_check() -> dict:
    """Show exact AUROC invariance alongside severe calibration & Net Benefit collapse.

    Under a strictly monotonic EHR/practice logit shift (model scores shifted by +1.65
    without updating intercept, e.g., due to clinical coding intensity drift or improved
    prophylaxis lowering true event risk), AUROC is mathematically unchanged while
    ECE spikes and decision-curve Net Benefit turns negative.
    """
    rng = random.Random(20501)
    n = 1200
    logits = [rng.gauss(-1.6, 1.15) for _ in range(n)]
    true_probs_t0 = [_sigmoid(z) for z in logits]
    labels_t0 = [1 if rng.random() < p else 0 for p in true_probs_t0]

    # Shift: true event hazard drops (logit - 0.5) while EHR feature drift inflates raw score (+1.15)
    # Net logit miscalibration on frozen model = +1.65 (strictly monotonic in original score)
    frozen_probs_t0 = true_probs_t0
    shifted_model_probs_t1 = [_sigmoid(z + 1.15) for z in logits]
    true_probs_t1 = [_sigmoid(z - 0.50) for z in logits]
    labels_t1 = [1 if rng.random() < p else 0 for p in true_probs_t1]
    recalibrated_probs_t1 = [_sigmoid((z + 1.15) - 1.65) for z in logits]

    # Note: compare exact rank-preservation on the same label realization vs temporal shift
    same_label_shifted_auroc = _metrics(shifted_model_probs_t1, labels_t0)["auroc"]
    return {
        "seed": 20501,
        "cohort_size_per_period": n,
        "decision_threshold": 0.20,
        "t0_baseline": _metrics(frozen_probs_t0, labels_t0),
        "t1_frozen_model_under_shift": _metrics(shifted_model_probs_t1, labels_t1),
        "t1_recalibrated_model": _metrics(recalibrated_probs_t1, labels_t1),
        "exact_monotonic_rank_invariance_auroc_check": {
            "t0_auroc": _metrics(frozen_probs_t0, labels_t0)["auroc"],
            "logit_shifted_auroc_same_labels": same_label_shifted_auroc,
        },
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20501",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_broad_ai_monitoring": query_clinical_trials(
            '("artificial intelligence" OR "machine learning") AND "monitoring" AND "clinical"'
        ),
        "clinicaltrials_drift_or_updating": query_clinical_trials(
            '("dataset shift" OR "concept drift" OR "model drift" OR "model updating" OR "post-market") AND ("machine learning" OR "artificial intelligence" OR "prediction model")'
        ),
        "loophole_simulation": deterministic_calibration_loophole_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

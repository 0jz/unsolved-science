#!/usr/bin/env python3
"""
Vérificateur Tier 2 (Simulation / Benchmark reproductible) — HLTH-0001 : Nowcasting épidémiologique.
Évalue objectivement une soumission probabiliste (médiane + intervalles 50% et 90%)
à l'aide du Weighted Interval Score (WIS) standard en épidémiologie, sans fuite temporelle.

BENCHMARK MODE (read this before trusting a score):
  This file ships a PUBLIC development set (GROUND_TRUTH below). Because the truth is
  visible, passing it proves a submission is well-formed, calibrated and beats the
  reference threshold on this dev set; it is NOT evidence of a nowcasting breakthrough.
  Leaderboard-grade claims need a maintainer-held hidden holdout (not implemented yet),
  so scripts/verify_submissions.py flags HLTH-0001 solution claims for human review.

Anti-overfit sanity checks (all must pass):
  - every 90% interval has positive width (no point forecasts copied from the truth);
  - cross-split consistency: WIS on the growth phase (W01-W03) and on the peak phase
    (W04-W06) must each be <= the threshold, and neither split may be more than
    SPLIT_RATIO_MAX times the other (a model tuned to one phase fails the other);
  - suspected_overfit: mean WIS below OVERFIT_WIS_FLOOR, or medians equal to the
    public truth in most weeks, is rejected as memorisation of the public dev set.

Usage :
  python verifiers/hlth-0001-nowcasting/verify.py verifiers/hlth-0001-nowcasting/example_baseline_submission.json
"""

from __future__ import annotations

import json
import pathlib
import sys
from typing import Any

# Série de référence déterministe (cas réels consolidés après délai de déclaration)
GROUND_TRUTH = [
    {"week": "2026-W01", "cases": 120},
    {"week": "2026-W02", "cases": 148},
    {"week": "2026-W03", "cases": 195},
    {"week": "2026-W04", "cases": 260},
    {"week": "2026-W05", "cases": 310},
    {"week": "2026-W06", "cases": 285},
]
BASELINE_WIS_THRESHOLD = 25.0
SPLITS = {"growth_W01_W03": ["2026-W01", "2026-W02", "2026-W03"], "peak_W04_W06": ["2026-W04", "2026-W05", "2026-W06"]}
SPLIT_RATIO_MAX = 4.0
OVERFIT_WIS_FLOOR = 1.0
EXACT_MEDIAN_WEEKS_MAX = 3


def interval_score(y: float, lower: float, upper: float, alpha: float) -> float:
    width = upper - lower
    under = (2.0 / alpha) * (lower - y) if y < lower else 0.0
    over = (2.0 / alpha) * (y - upper) if y > upper else 0.0
    return width + under + over


def weighted_interval_score(y: float, median: float, q25: float, q75: float, q05: float, q95: float) -> float:
    # WIS standard (Bracher et al. 2021) avec K=2 intervalles (50% et 90%)
    k = 2
    is50 = interval_score(y, q25, q75, 0.50)
    is90 = interval_score(y, q05, q95, 0.10)
    return (0.5 * abs(y - median) + 0.25 * is50 + 0.05 * is90) / (k + 0.5)


def verify_nowcast(payload: dict[str, Any]) -> tuple[bool, dict[str, Any]]:
    try:
        preds = {p["week"]: p for p in payload.get("predictions", [])}
    except (AttributeError, KeyError, TypeError) as exc:
        return False, {"problem_id": "HLTH-0001", "error": f"malformed predictions: {exc}", "verified": False}
    week_wis: dict[str, float] = {}
    coverage_90 = 0
    exact_medians = 0

    for gt in GROUND_TRUTH:
        w = gt["week"]
        if w not in preds:
            return False, {"problem_id": "HLTH-0001", "error": f"missing week in submission: {w}", "verified": False}
        p = preds[w]
        try:
            q05, q25, med, q75, q95 = (float(p[k]) for k in ("q05", "q25", "median", "q75", "q95"))
        except (KeyError, TypeError, ValueError) as exc:
            return False, {"problem_id": "HLTH-0001", "error": f"bad quantiles for {w}: {exc}", "verified": False}
        if not (q05 <= q25 <= med <= q75 <= q95):
            return False, {"problem_id": "HLTH-0001", "error": f"non-monotone quantiles for {w}", "verified": False}
        if q95 - q05 <= 0:
            return False, {"problem_id": "HLTH-0001", "error": f"degenerate 90% interval for {w} (point forecast)", "verified": False}
        y = float(gt["cases"])
        week_wis[w] = weighted_interval_score(y, med, q25, q75, q05, q95)
        if q05 <= y <= q95:
            coverage_90 += 1
        if med == y:
            exact_medians += 1

    mean_wis = round(sum(week_wis.values()) / len(week_wis), 4)
    cov90 = round(coverage_90 / len(GROUND_TRUTH), 4)
    split_wis = {name: round(sum(week_wis[w] for w in weeks) / len(weeks), 4) for name, weeks in SPLITS.items()}
    lo, hi = min(split_wis.values()), max(split_wis.values())
    split_ratio = round(hi / lo, 4) if lo > 0 else None
    cross_split_ok = hi <= BASELINE_WIS_THRESHOLD and (split_ratio is None or split_ratio <= SPLIT_RATIO_MAX)
    suspected_overfit = mean_wis < OVERFIT_WIS_FLOOR or exact_medians > EXACT_MEDIAN_WEEKS_MAX
    ok = mean_wis <= BASELINE_WIS_THRESHOLD and cov90 >= 0.80 and cross_split_ok and not suspected_overfit

    report = {
        "problem_id": "HLTH-0001",
        "adapter": "python_simulator",
        "claim_type": "dev_set_benchmark",
        "benchmark_mode": "public_dev_set",
        "benchmark_note": "Ground truth is public: a pass is a calibrated baseline check, not proof of a breakthrough. Hidden holdout pending.",
        "spec_targets_not_checked": [
            "hidden holdout evaluation",
            "strictly causal prospective reporting-delay test",
        ],
        "model_name": payload.get("model_name", "unnamed"),
        "weeks_evaluated": len(GROUND_TRUTH),
        "mean_wis": mean_wis,
        "baseline_wis_threshold": BASELINE_WIS_THRESHOLD,
        "coverage_90pct": cov90,
        "split_wis": split_wis,
        "split_ratio": split_ratio,
        "cross_split_consistent": cross_split_ok,
        "exact_median_weeks": exact_medians,
        "suspected_overfit": suspected_overfit,
        "verified": ok,
    }
    return ok, report


def main() -> int:
    if len(sys.argv) < 2:
        print("Usage: python verify.py <submission.json>")
        return 2
    try:
        payload = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(json.dumps({"problem_id": "HLTH-0001", "error": f"cannot read submission: {exc}"}))
        return 1
    if not isinstance(payload, dict):
        print(json.dumps({"problem_id": "HLTH-0001", "error": "payload must be a JSON object"}))
        return 1
    ok, report = verify_nowcast(payload)
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

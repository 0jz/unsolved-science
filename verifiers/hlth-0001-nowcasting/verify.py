#!/usr/bin/env python3
"""
Vérificateur Tier 2 (Simulation / Benchmark reproductible) — HLTH-0001 : Nowcasting épidémiologique.
Évalue objectivement une soumission probabiliste (médiane + intervalles 50% et 90%)
à l'aide du Weighted Interval Score (WIS) standard en épidémiologie, sans fuite temporelle.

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
    preds = {p["week"]: p for p in payload.get("predictions", [])}
    scores = []
    coverage_90 = 0

    for gt in GROUND_TRUTH:
        w = gt["week"]
        if w not in preds:
            return False, {"error": f"Semaine manquante dans la soumission : {w}"}
        p = preds[w]
        q05, q25, med, q75, q95 = (
            float(p["q05"]),
            float(p["q25"]),
            float(p["median"]),
            float(p["q75"]),
            float(p["q95"]),
        )
        if not (q05 <= q25 <= med <= q75 <= q95):
            return False, {"error": f"Quantiles non monotones pour {w}"}
        y = float(gt["cases"])
        scores.append(weighted_interval_score(y, med, q25, q75, q05, q95))
        if q05 <= y <= q95:
            coverage_90 += 1

    mean_wis = round(sum(scores) / len(scores), 4)
    cov90 = round(coverage_90 / len(GROUND_TRUTH), 4)
    ok = mean_wis <= BASELINE_WIS_THRESHOLD and cov90 >= 0.80

    report = {
        "problem_id": "HLTH-0001",
        "adapter": "python_simulator",
        "model_name": payload.get("model_name", "unnamed"),
        "weeks_evaluated": len(GROUND_TRUTH),
        "mean_wis": mean_wis,
        "baseline_wis_threshold": BASELINE_WIS_THRESHOLD,
        "coverage_90pct": cov90,
        "verified": ok,
    }
    return ok, report


def main() -> int:
    if len(sys.argv) < 2:
        print("Usage: python verify.py <submission.json>")
        return 2
    path = pathlib.Path(sys.argv[1])
    payload = json.loads(path.read_text(encoding="utf-8"))
    ok, report = verify_nowcast(payload)
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

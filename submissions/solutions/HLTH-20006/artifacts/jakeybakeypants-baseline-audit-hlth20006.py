#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API + numerical baseline audit for HLTH-20006:
"Continuous Glucose Monitoring Time Series and Hypo/Hyperglycemia Prevention:
 Requirements, Methods, Open Problems"

Queries & computations:
1. Crossref REST API: verifies the 2008 source review (doi:10.2174/157339908785294361),
   the 2019 International Consensus on Time in Range (Battelino et al. Diabetes Care 2019,
   doi:10.2337/dci19-0028), and the landmark 6-month closed-loop AID RCT (Brown et al.
   NEJM 2019, doi:10.1056/NEJMoa1907863).
2. ClinicalTrials.gov REST API v2: quantifies CGM and automated insulin delivery (AID) /
   closed-loop interventional trial landscapes, including exercise-induced hypoglycemia
   and fully closed-loop / unannounced-meal frontiers.
3. Reproducible numerical proof of the RMSE-vs-Hypoglycemia-Safety loophole:
   Evaluates a naive persistence (last-value) 30-min predictor on a realistic 24-hour
   5-min CGM trace containing a rapid post-exercise Level-2 hypoglycemic plunge
   (<54 mg/dL), showing low global RMSE alongside catastrophic Level-2 hypoglycemia
   miss rate (0% lead time) and high-risk overestimate bias.
"""

from __future__ import annotations

import json
import math
import os
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str, timeout: int = 25) -> Any:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8")
        return json.loads(raw) if raw.strip() else {}


def query_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(doi)}").get("message", {})
    issued = msg.get("issued", {}).get("date-parts", [[None]])
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": (msg.get("title") or [""])[0],
        "container_title": (msg.get("container-title") or [""])[0],
        "year": issued[0][0] if issued and issued[0] else None,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def ctgov_count(params: dict[str, str]) -> int:
    q = dict(params)
    q["countTotal"] = "true"
    q["pageSize"] = "1"
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(q)
    res = fetch_json(url)
    return int(res.get("totalCount", 0))


def simulate_rmse_vs_hypo_loophole() -> dict[str, Any]:
    """
    Deterministic 24-hour 5-minute CGM trace (288 samples):
    - Baseline euglycemia ~125 mg/dL with mild circadian/meal variation
    - One rapid post-exercise hypoglycemic drop (samples 180..192: 120 -> 48 mg/dL)
      followed by recovery (samples 193..204: 48 -> 115 mg/dL).
    Evaluates a naive 30-min (6-step) persistence predictor y_hat(t+6) = y(t).
    """
    n = 288
    horizon = 6  # 30 minutes at 5-min sampling
    bg: list[float] = []
    for t in range(n):
        val = 125.0 + 12.0 * math.sin(2.0 * math.pi * t / 96.0)
        # Breakfast & lunch gentle postprandial excursions
        if 84 <= t <= 108:
            val += 35.0 * math.sin(math.pi * (t - 84) / 24.0)
        if 144 <= t <= 168:
            val += 30.0 * math.sin(math.pi * (t - 144) / 24.0)
        # Rapid post-exercise hypoglycemic plunge (t=180..192 -> nadir 48 mg/dL)
        if 180 <= t <= 192:
            frac = (t - 180) / 12.0
            val = 120.0 - 72.0 * frac
        elif 193 <= t <= 204:
            frac = (t - 192) / 12.0
            val = 48.0 + 67.0 * frac
        bg.append(round(val, 2))

    sq_errs = []
    hypo_l1_true = 0
    hypo_l1_detected_in_advance = 0
    hypo_l2_true = 0
    hypo_l2_detected_in_advance = 0
    hypo_l2_overestimates = []

    for t in range(n - horizon):
        y_true = bg[t + horizon]
        y_pred = bg[t]  # naive persistence 30-min forecast
        err = y_pred - y_true
        sq_errs.append(err * err)
        if y_true < 70.0:
            hypo_l1_true += 1
            if y_pred < 70.0:
                hypo_l1_detected_in_advance += 1
        if y_true < 54.0:
            hypo_l2_true += 1
            if y_pred < 54.0:
                hypo_l2_detected_in_advance += 1
            hypo_l2_overestimates.append(err)

    global_rmse = round(math.sqrt(sum(sq_errs) / len(sq_errs)), 2)
    hypo_l2_mean_overestimate = (
        round(sum(hypo_l2_overestimates) / len(hypo_l2_overestimates), 2)
        if hypo_l2_overestimates
        else 0.0
    )
    return {
        "sampling_interval_min": 5,
        "prediction_horizon_min": 30,
        "total_forecast_steps": len(sq_errs),
        "naive_persistence_global_rmse_mg_dL": global_rmse,
        "level1_hypo_lt70_steps": hypo_l1_true,
        "level1_hypo_30min_advance_recall_pct": round(100.0 * hypo_l1_detected_in_advance / hypo_l1_true, 1),
        "level2_hypo_lt54_steps": hypo_l2_true,
        "level2_hypo_30min_advance_recall_pct": round(100.0 * hypo_l2_detected_in_advance / hypo_l2_true, 1),
        "level2_hypo_mean_dangerous_overestimate_mg_dL": hypo_l2_mean_overestimate,
    }


def main() -> None:
    crossref = {
        "HLTH_20006_Sparacino_2008_Source": query_crossref("10.2174/157339908785294361"),
        "Battelino_2019_DiabetesCare_TIR_Consensus": query_crossref("10.2337/dci19-0028"),
        "Brown_2019_NEJM_ControlIQ_RCT": query_crossref("10.1056/NEJMoa1907863"),
    }

    ctgov = {
        "interventional_cgm_trials": ctgov_count(
            {
                "query.intr": "continuous glucose monitoring OR CGM",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
        "interventional_closed_loop_aid_trials": ctgov_count(
            {
                "query.term": "\"closed-loop\" OR \"automated insulin delivery\" OR \"artificial pancreas\"",
                "query.cond": "diabetes",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
        "interventional_aid_exercise_hypoglycemia_trials": ctgov_count(
            {
                "query.term": "(\"closed-loop\" OR \"automated insulin delivery\") AND exercise AND hypoglycemia",
                "query.cond": "diabetes",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
        "interventional_fully_closed_loop_unannounced_meal_trials": ctgov_count(
            {
                "query.term": "\"fully closed-loop\" OR \"unannounced meal\" OR \"unannounced meals\"",
                "query.cond": "diabetes",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
    }

    loophole_sim = simulate_rmse_vs_hypo_loophole()

    results = {
        "problem_id": "HLTH-20006",
        "audit_utc_timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": {
            "source_year_pre_aid_era": 2008,
            "ctgov_interventional_cgm_trials": ctgov["interventional_cgm_trials"],
            "ctgov_interventional_closed_loop_aid_trials": ctgov["interventional_closed_loop_aid_trials"],
            "ctgov_aid_exercise_hypoglycemia_trials": ctgov["interventional_aid_exercise_hypoglycemia_trials"],
            "ctgov_fully_closed_loop_unannounced_meal_trials": ctgov["interventional_fully_closed_loop_unannounced_meal_trials"],
            "naive_persistence_global_rmse_mg_dL": loophole_sim["naive_persistence_global_rmse_mg_dL"],
            "naive_persistence_level2_hypo_30min_recall_pct": loophole_sim["level2_hypo_30min_advance_recall_pct"],
            "naive_persistence_level2_mean_overestimate_mg_dL": loophole_sim["level2_hypo_mean_dangerous_overestimate_mg_dL"],
        },
        "crossref_literature_baseline": crossref,
        "clinicaltrials_v2_cgm_aid_landscape": ctgov,
        "rmse_vs_hypoglycemia_safety_loophole_demo": loophole_sim,
    }

    out_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "jakeybakeypants-baseline-audit-hlth20006-results.json",
    )
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
        f.write("\n")

    print(json.dumps(results["summary"], indent=2))
    print(f"Wrote live audit results to {out_path}")


if __name__ == "__main__":
    main()

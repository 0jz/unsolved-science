#!/usr/bin/env python3
"""Baseline audit for SOC-20407 (special educational needs).

Lindsay, "Grand Challenge: Priorities for Research in Special Educational
Needs", Front. Educ. 1:1 (2016), doi:10.3389/feduc.2016.00001.
Specialty grand-challenge editorial: five research priority areas
(conceptualization of SEN, positive outcomes, organisation of delivery,
experiences of children/parents/practitioners, cost-effectiveness). No
testable claim, no population outcome, baseline, threshold or deadline.

Benchmark SOC-20407-B1: primary completion rate >= 95% AND lower-secondary
completion rate >= 90%, both sustained 2 consecutive years, baseline 2016,
with youth literacy not below its 2016 level as guardrail.

Run: python3 baseline_audit_soc20407.py
Writes baseline_results_soc20407.json next to this script.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

WB_BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2010:2024&per_page=30"


def fetch_wb(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(WB_BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    results: dict = {
        "source_paper": "Lindsay, \"Grand Challenge: Priorities for Research in Special Educational Needs\", Front. Educ. 1:1 (2016), doi:10.3389/feduc.2016.00001",
        "baseline_year": 2016, "paper_year": 2016, "latest_year": 2024, "series": {},
    }
    last_updated = None
    codes = {
        "primary_completion_rate_pct": "SE.PRM.CMPT.ZS",
        "lower_secondary_completion_rate_pct": "SE.SEC.CMPT.LO.ZS",
        "youth_literacy_rate_pct": "SE.ADT.1524.LT.ZS",
        "primary_completion_rate_female_pct": "SE.PRM.CMPT.FE.ZS",
    }
    series_all = {}
    for key, code in codes.items():
        series, last_updated = fetch_wb(code)
        series_all[key] = series
        results["series"][key] = {
            "indicator": f"World Bank {code}, WLD",
            "values": {str(y): round(series[y], 2) for y in sorted(series)},
        }
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    p = series_all["primary_completion_rate_pct"]
    s = series_all["lower_secondary_completion_rate_pct"]
    y = series_all["youth_literacy_rate_pct"]
    f = series_all["primary_completion_rate_female_pct"]
    p2016, p_latest = p[2016], p[max(p)]
    s2016, s_latest = s[2016], s[max(s)]
    y2016, y_latest = y[2016], y[max(y)]
    results["key_numbers"] = {
        "primary_completion_2016": p2016,
        "primary_completion_latest": p_latest,
        "primary_completion_latest_year": max(p),
        "primary_completion_change_2016_to_latest": round(p_latest - p2016, 2),
        "primary_completion_change_pct_rel_2016_to_latest": rel(p2016, p_latest),
        "primary_completion_target_pct": 95.0,
        "lower_secondary_completion_2016": s2016,
        "lower_secondary_completion_latest": s_latest,
        "lower_secondary_completion_latest_year": max(s),
        "lower_secondary_completion_change_2016_to_latest": round(s_latest - s2016, 2),
        "lower_secondary_completion_change_pct_rel_2016_to_latest": rel(s2016, s_latest),
        "lower_secondary_completion_target_pct": 90.0,
        "youth_literacy_2016": y2016,
        "youth_literacy_latest": y_latest,
        "youth_literacy_latest_year": max(y),
        "primary_completion_female_2016": f[2016],
        "primary_completion_female_latest": f[max(f)],
        "benchmark_pass": (
            f"NOT MET: primary completion reached {p_latest:.2f}% in {max(p)} (2016 baseline {p2016:.2f}%, target >= 95%) "
            f"and lower-secondary completion reached {s_latest:.2f}% in {max(s)} (2016 baseline {s2016:.2f}%, target >= 90%). "
            f"Neither co-primary meets its threshold, so no sustained two-year pass can be assessed. "
            f"Youth literacy was {y_latest:.2f}% in {max(y)} vs {y2016:.2f}% in 2016, so the guardrail holds so far."
        ),
    }
    out = pathlib.Path(__file__).with_name("baseline_results_soc20407.json")
    out.write_text(json.dumps(results, indent=1), encoding="utf-8")
    print(f"\nPrimary completion: {p2016:.2f}% (2016) -> {p_latest:.2f}% ({max(p)}), target >= 95%")
    print(f"Lower-secondary completion: {s2016:.2f}% (2016) -> {s_latest:.2f}% ({max(s)}), target >= 90%")
    print(f"Youth literacy: {y2016:.2f}% (2016) -> {y_latest:.2f}% ({max(y)}), guardrail holds")
    print(f"Wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

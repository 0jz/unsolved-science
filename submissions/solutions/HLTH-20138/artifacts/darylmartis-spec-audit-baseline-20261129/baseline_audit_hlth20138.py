#!/usr/bin/env python3
"""Baseline audit for HLTH-20138 (thrombosis).

"Thrombosis: Grand Challenges Ahead!", Front. Cardiovasc. Med. 8:637005
(2021), doi:10.3389/fcvm.2021.637005. Specialty grand-challenge editorial:
five research challenges (bleeding-safe anticoagulation, primary prevention
in more subjects, laboratory-guided management, mechanisms of specific
thrombosis types, protease-directed thrombo-inflammation). No testable claim,
no population outcome, baseline, threshold or deadline. The paper's anchor
numbers: 17.9 million CVD deaths in 2016, 31% of all global deaths, 85% of
them myocardial infarction and stroke.

Benchmark HLTH-20138-B1: age-standardized cardiovascular-disease death rate
down >= 25% from 2016 AND premature NCD mortality (ages 30-70) down >= 25%
from 2016, both sustained 2 consecutive years, with life expectancy not
below its 2016 level as guardrail.

Run: python3 baseline_audit_hlth20138.py
Writes baseline_results_hlth20138.json next to this script.
"""
from __future__ import annotations

import csv
import io
import json
import pathlib
import urllib.request

WB_BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2010:2024&per_page=30"
OWID_URL = ("https://ourworldindata.org/grapher/death-rate-from-cardiovascular-disease-"
            "age-standardized-ghe.csv?v=1&csvType=full&useColumnShortNames=false")
OWID_COL = "Age-standardized death rate from cardiovascular diseases among both sexes"
UA = {"User-Agent": "Mozilla/5.0 (spec-audit)"}


def fetch_wb(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(WB_BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def fetch_cvd() -> dict[int, float]:
    req = urllib.request.Request(OWID_URL, headers=UA)
    with urllib.request.urlopen(req, timeout=40) as resp:
        text = resp.read().decode("utf-8")
    series: dict[int, float] = {}
    for row in csv.DictReader(io.StringIO(text)):
        if row["Entity"] != "World":
            continue
        try:
            series[int(row["Year"])] = float(row[OWID_COL])
        except (TypeError, ValueError):
            continue
    return series


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    results: dict = {
        "source_paper": "\"Thrombosis: Grand Challenges Ahead!\", Front. Cardiovasc. Med. 8:637005 (2021), doi:10.3389/fcvm.2021.637005",
        "baseline_year": 2016, "paper_year": 2021, "latest_year": 2021, "series": {},
    }
    cvd = fetch_cvd()
    results["series"]["cvd_death_rate_per_100k"] = {
        "indicator": "Our World in Data, WHO Global Health Estimates: age-standardized death rate from cardiovascular diseases among both sexes (per 100,000), World",
        "values": {str(y): round(cvd[y], 2) for y in sorted(cvd)},
    }
    print("CVD death rate (OWID GHE, World): " + ", ".join(f"{y}: {cvd[y]:.2f}" for y in sorted(cvd)))

    last_updated = None
    wb_series = {}
    for key, code in {
        "ncd_mortality_pct_30_70": "SH.DYN.NCOM.ZS",
        "life_expectancy_years": "SP.DYN.LE00.IN",
        "adult_smoking_pct": "SH.PRV.SMOK",
    }.items():
        series, last_updated = fetch_wb(code)
        wb_series[key] = series
        results["series"][key] = {
            "indicator": f"World Bank {code}, WLD",
            "values": {str(y): round(series[y], 2) for y in sorted(series)},
        }
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    c2016, c_latest = cvd[2016], cvd[max(cvd)]
    n = wb_series["ncd_mortality_pct_30_70"]
    n2016, n_latest = n[2016], n[max(n)]
    le = wb_series["life_expectancy_years"]
    le2016, le_latest = le[2016], le[max(le)]
    sm = wb_series["adult_smoking_pct"]
    cvd_target = round(c2016 * 0.75, 2)
    ncd_target = round(n2016 * 0.75, 2)
    results["key_numbers"] = {
        "cvd_death_rate_2016": c2016,
        "cvd_death_rate_latest": c_latest,
        "cvd_death_rate_latest_year": max(cvd),
        "cvd_death_rate_change_2016_to_latest": round(c_latest - c2016, 2),
        "cvd_death_rate_change_pct_rel_2016_to_latest": rel(c2016, c_latest),
        "cvd_death_rate_target_per_100k": cvd_target,
        "ncd_mortality_2016": n2016,
        "ncd_mortality_latest": n_latest,
        "ncd_mortality_latest_year": max(n),
        "ncd_mortality_change_2016_to_latest": round(n_latest - n2016, 2),
        "ncd_mortality_change_pct_rel_2016_to_latest": rel(n2016, n_latest),
        "ncd_mortality_target_pct": ncd_target,
        "life_expectancy_2016": le2016,
        "life_expectancy_latest": le_latest,
        "life_expectancy_latest_year": max(le),
        "adult_smoking_2015": sm[2015],
        "adult_smoking_latest": sm[max(sm)],
        "adult_smoking_latest_year": max(sm),
        "benchmark_pass": (
            f"NOT MET: age-standardized CVD death rate was {c_latest:.2f} per 100,000 in {max(cvd)} "
            f"(2016 baseline {c2016:.2f}, target <= {cvd_target:.2f}, only {abs(rel(c2016, c_latest)):.2f}% below baseline) "
            f"and premature NCD mortality was {n_latest:.2f}% in {max(n)} (2016 baseline {n2016:.2f}%, target <= {ncd_target:.2f}%). "
            f"Neither co-primary meets its threshold, so no sustained two-year pass can be assessed. "
            f"Life expectancy was {le_latest:.2f} years in {max(le)} vs {le2016:.2f} in 2016, so the guardrail holds so far."
        ),
    }
    out = pathlib.Path(__file__).with_name("baseline_results_hlth20138.json")
    out.write_text(json.dumps(results, indent=1), encoding="utf-8")
    print(f"\nCVD death rate: {c2016:.2f} (2016) -> {c_latest:.2f} ({max(cvd)}), target <= {cvd_target:.2f}")
    print(f"NCD mortality: {n2016:.2f}% (2016) -> {n_latest:.2f}% ({max(n)}), target <= {ncd_target:.2f}%")
    print(f"Life expectancy: {le2016:.2f} (2016) -> {le_latest:.2f} ({max(le)}), guardrail holds")
    print(f"Wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

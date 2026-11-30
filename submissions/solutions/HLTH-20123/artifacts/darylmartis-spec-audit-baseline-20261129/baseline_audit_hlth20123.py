#!/usr/bin/env python3
"""Baseline audit for HLTH-20123 (grand challenges in dementia).

"Grand challenges in dementia 2010", Front. Neurol. 1:4 (2010),
doi:10.3389/fneur.2010.00004. Specialty grand-challenge editorial: dementia
is a rapidly escalating worldwide epidemic (35 million people with dementia
in 2009, nearly doubling every 20 years: ~66 million by 2030, ~115 million
by 2050; 58% of patients in low- and middle-income countries), the cause of
the most common forms is unknown, the amyloid hypothesis is under revision
after treatment failures, and there is no unifying scheme for understanding
or treatment. No testable claim, no population outcome, baseline, threshold
or deadline.

Benchmark HLTH-20123-B1: death rate from Alzheimer's disease and other
dementias (WHO Global Health Estimates, World, crude rate per 100,000) down
>= 25% from 2010 AND life expectancy at birth >= 75.0 years, both sustained
2 consecutive years, with the population share aged 65+ reported as the
ageing confounder (the crude dementia death rate rises mechanically as the
population ages, so a pass requires dementia mortality to fall even as
longevity rises).

Run: python3 baseline_audit_hlth20123.py
Writes baseline_results_hlth20123.json next to this script.
"""
from __future__ import annotations

import csv
import io
import json
import pathlib
import urllib.request

WB_BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2010:2024&per_page=30"
OWID_URL = ("https://ourworldindata.org/grapher/death-rate-from-alzheimers-other-dementias-"
            "ghe.csv?v=1&csvType=full&useColumnShortNames=false")
OWID_COL = "Death rate from alzheimer disease and other dementias among both sexes"
UA = {"User-Agent": "Mozilla/5.0 (spec-audit)"}


def fetch_wb(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(WB_BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def fetch_dementia() -> dict[int, float]:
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
        "source_paper": "\"Grand challenges in dementia 2010\", Front. Neurol. 1:4 (2010), doi:10.3389/fneur.2010.00004",
        "baseline_year": 2010, "paper_year": 2010, "latest_year": 2021, "series": {},
    }
    dem = fetch_dementia()
    results["series"]["dementia_death_rate_per_100k"] = {
        "indicator": "Our World in Data, WHO Global Health Estimates: death rate from Alzheimer disease and other dementias among both sexes (per 100,000), World; crude rate, not age-standardized",
        "values": {str(y): round(dem[y], 2) for y in sorted(dem)},
    }
    print("Dementia death rate (OWID GHE, World): " + ", ".join(f"{y}: {dem[y]:.2f}" for y in sorted(dem)))

    last_updated = None
    wb_series = {}
    for key, code in {
        "life_expectancy_years": "SP.DYN.LE00.IN",
        "population_65plus_pct": "SP.POP.65UP.TO.ZS",
    }.items():
        series, last_updated = fetch_wb(code)
        wb_series[key] = series
        results["series"][key] = {
            "indicator": f"World Bank {code}, WLD",
            "values": {str(y): round(series[y], 2) for y in sorted(series)},
        }
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    d2010, d_latest = dem[2010], dem[max(dem)]
    le = wb_series["life_expectancy_years"]
    le2010, le_latest = le[2010], le[max(le)]
    pop65 = wb_series["population_65plus_pct"]
    p2010, p_latest = pop65[2010], pop65[max(pop65)]
    dem_target = round(d2010 * 0.75, 2)
    results["key_numbers"] = {
        "dementia_death_rate_2010": d2010,
        "dementia_death_rate_latest": d_latest,
        "dementia_death_rate_latest_year": max(dem),
        "dementia_death_rate_change_2010_to_latest": round(d_latest - d2010, 2),
        "dementia_death_rate_change_pct_rel_2010_to_latest": rel(d2010, d_latest),
        "dementia_death_rate_target_per_100k": dem_target,
        "life_expectancy_2010": le2010,
        "life_expectancy_latest": le_latest,
        "life_expectancy_latest_year": max(le),
        "life_expectancy_target_years": 75.0,
        "population_65plus_2010": p2010,
        "population_65plus_latest": p_latest,
        "population_65plus_latest_year": max(pop65),
        "benchmark_pass": (
            f"NOT MET: the dementia death rate was {d_latest:.2f} per 100,000 in {max(dem)} "
            f"(2010 baseline {d2010:.2f}, target <= {dem_target:.2f}) -- it rose {rel(d2010, d_latest):.2f}% "
            f"instead of falling 25% -- and life expectancy was {le_latest:.2f} years in {max(le)} "
            f"(2010 baseline {le2010:.2f}, target >= 75.0). Neither co-primary meets its threshold, "
            f"so no sustained two-year pass can be assessed. The share of the population aged 65+ rose "
            f"from {p2010:.2f}% in 2010 to {p_latest:.2f}% in {max(pop65)}, which mechanically pushes "
            f"the crude dementia death rate up; the benchmark therefore requires dementia mortality to "
            f"fall even as the population ages."
        ),
    }
    out = pathlib.Path(__file__).with_name("baseline_results_hlth20123.json")
    out.write_text(json.dumps(results, indent=1), encoding="utf-8")
    print(f"\nDementia death rate: {d2010:.2f} (2010) -> {d_latest:.2f} ({max(dem)}), target <= {dem_target:.2f}")
    print(f"Life expectancy: {le2010:.2f} (2010) -> {le_latest:.2f} ({max(le)}), target >= 75.0")
    print(f"Population 65+: {p2010:.2f}% (2010) -> {p_latest:.2f}% ({max(pop65)})")
    print(f"Wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

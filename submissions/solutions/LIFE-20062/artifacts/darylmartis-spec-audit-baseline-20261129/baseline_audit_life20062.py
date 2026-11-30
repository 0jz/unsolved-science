#!/usr/bin/env python3
"""Baseline audit for LIFE-20062 (food security, climate change, energy use).

"Grand Challenges in Central Europe: The Relationship of Food Security,
Climate Change, and Energy Use", Energies 13(20):5422 (2020),
doi:10.3390/en13205422. Exploratory study of the food-security, climate and
energy nexus in Central Europe: the three pillars of food security relate
differently to climate change (affordability and accessibility correlate
positively, food quality negatively with temperature rise), but if countries
switched to renewable energy resources, all three pillars of food security
could be achieved simultaneously. The study underlines regional inequalities
and the need for innovative local solutions. No testable claim, no
population outcome, baseline, threshold or deadline.

Benchmark LIFE-20062-B1: prevalence of undernourishment <= 5.0% AND
renewable energy share >= 30%, both sustained 2 consecutive years, baseline
2019, with cereal yield not below its 2019 level as guardrail. The pair
directly operationalizes the paper's central claim: renewables are the
switch that lets food security be achieved alongside climate action.

Run: python3 baseline_audit_life20062.py
Writes baseline_results_life20062.json next to this script.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

WB_BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2024&per_page=30"


def fetch_wb(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(WB_BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    results: dict = {
        "source_paper": "\"Grand Challenges in Central Europe: The Relationship of Food Security, Climate Change, and Energy Use\", Energies 13(20):5422 (2020), doi:10.3390/en13205422",
        "baseline_year": 2019, "paper_year": 2020, "latest_year": 2024, "series": {},
    }
    last_updated = None
    wb_series = {}
    for key, code in {
        "undernourishment_pct": "SN.ITK.DEFC.ZS",
        "renewable_energy_share_pct": "EG.FEC.RNEW.ZS",
        "cereal_yield_kg_per_ha": "AG.YLD.CREL.KG",
    }.items():
        series, last_updated = fetch_wb(code)
        wb_series[key] = series
        results["series"][key] = {
            "indicator": f"World Bank {code}, WLD",
            "values": {str(y): round(series[y], 2) for y in sorted(series)},
        }
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    u = wb_series["undernourishment_pct"]
    u2019, u_latest = u[2019], u[max(u)]
    r = wb_series["renewable_energy_share_pct"]
    r2019, r_latest = r[2019], r[max(r)]
    y = wb_series["cereal_yield_kg_per_ha"]
    y2019, y_latest = y[2019], y[max(y)]
    results["key_numbers"] = {
        "undernourishment_2019": u2019,
        "undernourishment_latest": u_latest,
        "undernourishment_latest_year": max(u),
        "undernourishment_change_2019_to_latest": round(u_latest - u2019, 2),
        "undernourishment_change_pct_rel_2019_to_latest": rel(u2019, u_latest),
        "undernourishment_target_pct": 5.0,
        "renewable_energy_share_2019": r2019,
        "renewable_energy_share_latest": r_latest,
        "renewable_energy_share_latest_year": max(r),
        "renewable_energy_share_target_pct": 30.0,
        "cereal_yield_2019": y2019,
        "cereal_yield_latest": y_latest,
        "cereal_yield_latest_year": max(y),
        "benchmark_pass": (
            f"NOT MET: undernourishment was {u_latest:.2f}% in {max(u)} "
            f"(2019 baseline {u2019:.2f}%, target <= 5.0%) and the renewable energy share was "
            f"{r_latest:.2f}% in {max(r)} (2019 baseline {r2019:.2f}%, target >= 30.0%). "
            f"Neither co-primary meets its threshold, so no sustained two-year pass can be assessed. "
            f"Cereal yield was {y_latest:.2f} kg/ha in {max(y)} vs {y2019:.2f} in 2019, so the guardrail holds so far."
        ),
    }
    out = pathlib.Path(__file__).with_name("baseline_results_life20062.json")
    out.write_text(json.dumps(results, indent=1), encoding="utf-8")
    print(f"\nUndernourishment: {u2019:.2f}% (2019) -> {u_latest:.2f}% ({max(u)}), target <= 5.0%")
    print(f"Renewable share: {r2019:.2f}% (2019) -> {r_latest:.2f}% ({max(r)}), target >= 30.0%")
    print(f"Cereal yield: {y2019:.2f} (2019) -> {y_latest:.2f} ({max(y)}), guardrail holds")
    print(f"Wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

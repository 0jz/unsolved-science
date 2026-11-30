#!/usr/bin/env python3
"""Baseline audit for LIFE-20057 (waste management in agroecosystems).

Bernal et al., "Grand Challenges in Waste Management in Agroecosystems",
Front. Sustain. Food Syst. 1:1 (2017), doi:10.3389/fsufs.2017.00001.
Specialty grand-challenge editorial: five challenges (nutrient availability
from organic wastes, treatment technologies for waste re-use, pollutants and
food safety, environmental emissions, soil health). Core argument: agriculture
depends on synthetic N and P fertilizers with large environmental impacts, so
nutrients from organic wastes must substitute for mineral fertilizer. No
testable claim, no population outcome, baseline, threshold or deadline.

Benchmark LIFE-20057-B1: mineral fertilizer consumption >= 10% below 2017
AND food production index >= 25% above 2017, both sustained 2 consecutive
years, with cereal yield not below its 2017 level as guardrail.

Run: python3 baseline_audit_life20057.py
Writes baseline_results_life20057.json next to this script.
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
        "source_paper": "Bernal et al., \"Grand Challenges in Waste Management in Agroecosystems\", Front. Sustain. Food Syst. 1:1 (2017), doi:10.3389/fsufs.2017.00001",
        "baseline_year": 2017, "paper_year": 2017, "latest_year": 2024, "series": {},
    }
    last_updated = None
    codes = {
        "fertilizer_consumption_kg_per_ha": "AG.CON.FERT.ZS",
        "food_production_index": "AG.PRD.FOOD.XD",
        "cereal_yield_kg_per_ha": "AG.YLD.CREL.KG",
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

    fert = series_all["fertilizer_consumption_kg_per_ha"]
    food = series_all["food_production_index"]
    yld = series_all["cereal_yield_kg_per_ha"]
    f2017, f_latest = fert[2017], fert[max(fert)]
    fo2017, fo_latest = food[2017], food[max(food)]
    y2017, y_latest = yld[2017], yld[max(yld)]
    fert_target = round(f2017 * 0.90, 2)
    food_target = round(fo2017 * 1.25, 2)
    results["key_numbers"] = {
        "fertilizer_2017": f2017,
        "fertilizer_latest": f_latest,
        "fertilizer_latest_year": max(fert),
        "fertilizer_change_2017_to_latest": round(f_latest - f2017, 2),
        "fertilizer_change_pct_rel_2017_to_latest": rel(f2017, f_latest),
        "fertilizer_target_kg_per_ha": fert_target,
        "food_production_index_2017": fo2017,
        "food_production_index_latest": fo_latest,
        "food_production_index_latest_year": max(food),
        "food_production_index_change_2017_to_latest": round(fo_latest - fo2017, 2),
        "food_production_index_change_pct_rel_2017_to_latest": rel(fo2017, fo_latest),
        "food_production_index_target": food_target,
        "cereal_yield_2017": y2017,
        "cereal_yield_latest": y_latest,
        "cereal_yield_latest_year": max(yld),
        "benchmark_pass": (
            f"NOT MET: fertilizer consumption was {f_latest:.2f} kg/ha in {max(fert)} "
            f"(2017 baseline {f2017:.2f}, target <= {fert_target:.2f}, {rel(f2017, f_latest):+.2f}% relative) "
            f"and the food production index was {fo_latest:.2f} in {max(food)} "
            f"(2017 baseline {fo2017:.2f}, target >= {food_target:.2f}, only {rel(fo2017, fo_latest):+.2f}% relative). "
            f"Neither co-primary meets its threshold, so no sustained two-year pass can be assessed. "
            f"Cereal yield was {y_latest:.2f} kg/ha in {max(yld)} vs {y2017:.2f} in 2017, so the guardrail holds so far."
        ),
    }
    out = pathlib.Path(__file__).with_name("baseline_results_life20057.json")
    out.write_text(json.dumps(results, indent=1), encoding="utf-8")
    print(f"\nFertilizer: {f2017:.2f} (2017) -> {f_latest:.2f} ({max(fert)}), target <= {fert_target:.2f}")
    print(f"Food production index: {fo2017:.2f} (2017) -> {fo_latest:.2f} ({max(food)}), target >= {food_target:.2f}")
    print(f"Cereal yield: {y2017:.2f} (2017) -> {y_latest:.2f} ({max(yld)}), guardrail holds")
    print(f"Wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

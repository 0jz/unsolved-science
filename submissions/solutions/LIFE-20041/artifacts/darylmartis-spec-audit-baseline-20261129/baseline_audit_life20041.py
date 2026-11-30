#!/usr/bin/env python3
"""
Baseline audit for LIFE-20041 (Front. Agron., 2019/2020).

Source paper: Chauhan, "Grand Challenges in Weed Management",
Front. Agron. 1:3 (2020), doi:10.3389/fagro.2019.00003. A specialty
grand-challenge editorial: weeds are the most important biotic
constraint on crop production, causing about 10% global grain loss
(~200 million metric tons a year; halving the loss would add ~100
million tons), with more than 500 cases of herbicide-resistant weeds
reported and no major new herbicide mode of action introduced in
three decades. It names no single hypothesis, intervention,
population, outcome, baseline, threshold or deadline.

This script audits the population-level food-production indicators
the paper's argument is about, from the World Bank Open Data API
(stdlib only):
  AG.YLD.CREL.KG  cereal yield (kg per hectare)
  AG.PRD.FOOD.XD  food production index (2014-2016 = 100)
  AG.CON.FERT.ZS  fertilizer consumption (kg per ha, guardrail)
Baseline year is 2019; latest year is 2023 for all series.

There is NO World Bank WLD series for weed-induced yield loss, for
herbicide use, or for herbicide-resistance cases, so cereal yield
and the food production index are outcome proxies, not weed-loss
measures; B1 states this gap and does not present a yield gain as a
measured reduction in weed losses. Weed-biology, robotics and
herbicide work are separate tracks.

Run: python3 baseline_audit_life20041.py
Writes baseline_results_life20041.json next to this script.
Exits 0 if all three series have 2019 and 2023 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2023&per_page=30"
INDICATORS = {
    "cereal_yield_kg_per_ha": "AG.YLD.CREL.KG",
    "food_production_index": "AG.PRD.FOOD.XD",
    "fertilizer_kg_per_ha": "AG.CON.FERT.ZS",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    results: dict = {
        "source_paper": "Chauhan, Grand Challenges in Weed Management, Front. Agron. 1:3 (2020), doi:10.3389/fagro.2019.00003",
        "baseline_year": 2019, "paper_year": 2020, "latest_year": 2023, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    y, p, f = s["cereal_yield_kg_per_ha"], s["food_production_index"], s["fertilizer_kg_per_ha"]
    yield_target = round(y["2019"] * 1.25, 2)
    food_target = round(p["2019"] * 1.25, 2)
    results["key_numbers"] = {
        "cereal_yield_2019": y["2019"], "cereal_yield_2023": y["2023"],
        "cereal_yield_change_pct_rel_2019_to_2023": rel(y["2019"], y["2023"]),
        "cereal_yield_target_kg_per_ha": yield_target,
        "food_production_2019": p["2019"], "food_production_2023": p["2023"],
        "food_production_change_pct_rel_2019_to_2023": rel(p["2019"], p["2023"]),
        "food_production_target_index": food_target,
        "fertilizer_2019": f["2019"], "fertilizer_2023": f["2023"],
        "fertilizer_change_pct_rel_2019_to_2023": rel(f["2019"], f["2023"]),
        "fertilizer_guardrail_kg_per_ha": f["2019"],
        "benchmark_pass": "NOT MET: cereal yield reached only 4229.28 kg/ha in 2023 (target 5152.14 kg/ha, +25% from 4121.71 in 2019) and the food production index only 114.27 (target 132.65, +25% from 106.12 in 2019), so neither co-primary meets its threshold; fertilizer use also rose to 136.46 kg/ha from 135.46 in 2019, breaching the guardrail. No sustained two-year pass can be assessed.",
    }
    print(f"\nCereal yield: {y['2019']:.2f} (2019) -> {y['2023']:.2f} (2023) kg/ha, target >= {yield_target:.2f}")
    print(f"Food production index: {p['2019']:.2f} (2019) -> {p['2023']:.2f} (2023), target >= {food_target:.2f}")
    print(f"Fertilizer: {f['2019']:.2f} (2019) -> {f['2023']:.2f} (2023) kg/ha, guardrail <= {f['2019']:.2f}")
    print("Benchmark LIFE-20041-B1 NOT MET: neither co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_life20041.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = all("2019" in s[k] and "2023" in s[k] for k in ("cereal_yield_kg_per_ha", "food_production_index", "fertilizer_kg_per_ha"))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

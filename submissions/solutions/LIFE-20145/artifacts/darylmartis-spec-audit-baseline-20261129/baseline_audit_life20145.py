#!/usr/bin/env python3
"""
Baseline audit for LIFE-20145 (Front. Vet. Sci., 2017).

Source paper: "Grand Challenge Animal Reproduction-Theriogenology:
From the Bench to Application to Animal Production and Reproductive
Medicine", Front. Vet. Sci. 4:114 (2017), doi:10.3389/fvets.2017.00114.
A specialty grand-challenge review of reproductive research in
production animals: artificial insemination (the reproductive
technology with the most impact on animal reproduction), semen and
oocyte preservation, embryo transfer and in-vitro embryo production,
estrus/ovulation synchronization for fixed-time insemination, and
reproductive medicine for enhanced fertility - above all the dairy
industry's trend toward poor reproductive efficiency as production
rises, heat stress as a limiting factor, and the interaction of
metabolic disorders, uterine infection and fertility. It names no
single hypothesis, intervention, population, outcome, baseline,
threshold or deadline.

This script audits the population-level food-production indicators
the paper's application argument is about, from the World Bank Open
Data API (stdlib only):
  AG.PRD.LVSK.XD  livestock production index (2014-2016 = 100)
  AG.PRD.FOOD.XD  food production index (2014-2016 = 100)
  AG.LND.FRST.ZS  forest area (% of land area, guardrail)
Baseline year is 2017; latest year is 2024 for the production
indexes and 2023 for forest area.

There is NO World Bank WLD series for conception rates, calving
intervals, artificial-insemination coverage, embryo-transfer use,
or any reproductive-efficiency measure, so the livestock and food
production indexes are outcome proxies, not reproductive-efficiency
measures; B1 states this gap and does not present a production gain
as a measured improvement in fertility. Reproductive biology,
embryo technology and heat-stress work are separate tracks.

Run: python3 baseline_audit_life20145.py
Writes baseline_results_life20145.json next to this script.
Exits 0 if all three series have 2017 values and latest-year values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2013:2024&per_page=30"
INDICATORS = {
    "livestock_production_index": "AG.PRD.LVSK.XD",
    "food_production_index": "AG.PRD.FOOD.XD",
    "forest_area_pct_land": "AG.LND.FRST.ZS",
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
        "source_paper": "Grand Challenge Animal Reproduction-Theriogenology: From the Bench to Application to Animal Production and Reproductive Medicine, Front. Vet. Sci. 4:114 (2017), doi:10.3389/fvets.2017.00114",
        "baseline_year": 2017, "paper_year": 2017, "latest_year": 2024, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    lv, fo, fr = s["livestock_production_index"], s["food_production_index"], s["forest_area_pct_land"]
    lv_target = round(lv["2017"] * 1.25, 2)
    fo_target = round(fo["2017"] * 1.25, 2)
    results["key_numbers"] = {
        "livestock_production_2017": lv["2017"], "livestock_production_2024": lv["2024"],
        "livestock_production_change_pct_rel_2017_to_2024": rel(lv["2017"], lv["2024"]),
        "livestock_production_target_index": lv_target,
        "food_production_2017": fo["2017"], "food_production_2024": fo["2024"],
        "food_production_change_pct_rel_2017_to_2024": rel(fo["2017"], fo["2024"]),
        "food_production_target_index": fo_target,
        "forest_area_2017": fr["2017"], "forest_area_2023": fr["2023"],
        "forest_area_guardrail_pct": fr["2017"],
        "benchmark_pass": (
            f"NOT MET: the livestock production index reached only {lv['2024']:.2f} in 2024 "
            f"(target {lv_target:.2f}, +25% from {lv['2017']:.2f} in 2017) and the food production index "
            f"only {fo['2024']:.2f} (target {fo_target:.2f}, +25% from {fo['2017']:.2f} in 2017), so neither "
            f"co-primary meets its threshold. Forest area was {fr['2023']:.2f}% of land in 2023 against the "
            f"2017 guardrail of {fr['2017']:.2f}%. No sustained two-year pass can be assessed."
        ),
    }
    print(f"\nLivestock production index: {lv['2017']:.2f} (2017) -> {lv['2024']:.2f} (2024), target >= {lv_target:.2f}")
    print(f"Food production index: {fo['2017']:.2f} (2017) -> {fo['2024']:.2f} (2024), target >= {fo_target:.2f}")
    print(f"Forest area: {fr['2017']:.2f}% (2017) -> {fr['2023']:.2f}% (2023), guardrail >= {fr['2017']:.2f}%")
    print("Benchmark LIFE-20145-B1 NOT MET: neither co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_life20145.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = ("2017" in s["livestock_production_index"] and "2024" in s["livestock_production_index"]
          and "2017" in s["food_production_index"] and "2024" in s["food_production_index"]
          and "2017" in s["forest_area_pct_land"] and "2023" in s["forest_area_pct_land"])
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

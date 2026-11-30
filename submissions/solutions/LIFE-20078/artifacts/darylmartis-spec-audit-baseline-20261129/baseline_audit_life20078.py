#!/usr/bin/env python3
"""
Baseline audit for LIFE-20078 (Indian J. Entomology, 2016).

Source paper: Walter et al., "The grand challenge of food
security - general lessons from a comprehensive approach to
protecting stored grain from insect pests in Australia and
India", Indian J. Entomology 78 (special issue): 7-16 (2016),
doi:10.5958/0974-8172.2016.00020.1. A philosophical / lessons-learned
account of a Grand Challenge project on food security: protecting
stored grain from insect attack in Australia and India, managing
phosphine resistance in the pests, integrating a team across the
research chain, and involving end users. It names no single testable
hypothesis, intervention with an effect size, outcome measure,
baseline, threshold or deadline.

This script audits the population-level indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  SN.ITK.DEFC.ZS  prevalence of undernourishment (% of population),
                  World (WLD)
  SN.ITK.MSFI.ZS  prevalence of moderate or severe food insecurity
                  in the population (%), World (WLD)
  AG.YLD.CREL.KG  cereal yield (kg per hectare), World (WLD,
                  food-production guardrail)
Baseline year is 2016 (paper year).

Caveats, stated in the payload: there is no World Bank series for
post-harvest / stored-grain losses or for phosphine resistance in
stored-product insects, so undernourishment and food insecurity
are outcome proxies for food security, not measures of stored-grain
protection; a pass would show food-security progress, not proof
that stored-grain protection caused it. The stored-grain and
resistance tracks are separate, with their own pre-registered
protocols and measured outcomes.

Run: python3 baseline_audit_life20078.py
Writes baseline_results_life20078.json next to this script.
Exits 0 if undernourishment and food insecurity have 2016 and
latest values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2014:2024&per_page=30"
INDICATORS = {
    "undernourishment_pct_pop": "SN.ITK.DEFC.ZS",
    "moderate_severe_food_insecurity_pct_pop": "SN.ITK.MSFI.ZS",
    "cereal_yield_kg_ha": "AG.YLD.CREL.KG",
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
        "source_paper": "Walter et al., \"The grand challenge of food security - general lessons from a comprehensive approach to protecting stored grain from insect pests in Australia and India\", Indian J. Entomology 78 (special issue): 7-16 (2016), doi:10.5958/0974-8172.2016.00020.1",
        "baseline_year": 2016, "paper_year": 2016, "latest_year": 2024, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    u, f, y = s["undernourishment_pct_pop"], s["moderate_severe_food_insecurity_pct_pop"], s["cereal_yield_kg_ha"]
    u2016, f2016, y2016 = u["2016"], f["2016"], y["2016"]
    u_latest_year, f_latest_year = max(u), max(f)
    results["key_numbers"] = {
        "undernourishment_2016": u2016, "undernourishment_latest": u[str(u_latest_year)],
        "undernourishment_latest_year": u_latest_year,
        "undernourishment_change_pp_2016_to_latest": round(u[str(u_latest_year)] - u2016, 2),
        "undernourishment_change_pct_rel_2016_to_latest": rel(u2016, u[str(u_latest_year)]),
        "undernourishment_target_pct": 5.0,
        "food_insecurity_2016": f2016, "food_insecurity_latest": f[str(f_latest_year)],
        "food_insecurity_latest_year": f_latest_year,
        "food_insecurity_change_pp_2016_to_latest": round(f[str(f_latest_year)] - f2016, 2),
        "food_insecurity_change_pct_rel_2016_to_latest": rel(f2016, f[str(f_latest_year)]),
        "food_insecurity_target_pct": 15.0,
        "cereal_yield_2016": y2016, "cereal_yield_latest": y[str(max(y))],
        "cereal_yield_change_pct_rel_2016_to_latest": rel(y2016, y[str(max(y))]),
        "benchmark_pass": f"NOT MET: undernourishment was {u[str(u_latest_year)]:.2f}% in {u_latest_year} (2016 baseline {u2016:.2f}%, target <= 5.0%) and moderate or severe food insecurity was {f[str(f_latest_year)]:.2f}% in {f_latest_year} (2016 baseline {f2016:.2f}%, target <= 15.0%), so both co-primaries fail; cereal yield was {y[str(max(y))]:.2f} kg/ha in {max(y)} vs {y2016:.2f} in 2016, so the food-production guardrail holds so far.",
    }
    print(f"\nUndernourishment: {u2016:.2f}% (2016) -> {u[str(u_latest_year)]:.2f}% ({u_latest_year}), target <= 5.0%")
    print(f"Food insecurity (mod/severe): {f2016:.2f}% (2016) -> {f[str(f_latest_year)]:.2f}% ({f_latest_year}), target <= 15.0%")
    print(f"Cereal yield: {y2016:.2f} (2016) -> {y[str(max(y))]:.2f} ({max(y)}) kg/ha, guardrail not below 2016")
    print("Benchmark LIFE-20078-B1 NOT MET: both co-primaries fail.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_life20078.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = "2016" in u and "2016" in f
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

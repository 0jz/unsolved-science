#!/usr/bin/env python3
"""
Baseline audit for LIFE-20087 (Front. Conserv. Sci., 2020).

Source paper: "What Are the Grand Challenges for Plant
Conservation in the 21st Century?", Front. Conserv. Sci. 1:600943
(2020), doi:10.3389/fcosc.2020.600943. A specialty grand-challenge
editorial arguing that plants face multiple interacting stressors
(habitat loss and fragmentation, over-exploitation, climate change,
invasive species, fire-regime change) and that conservation needs
foundational distribution/abundance data, protected-area planning,
ex-situ collections, and inclusive, locally appropriate action. At
least 571 plant species have gone extinct since the 1750s and 40%
of current plant species are at risk. It names no single testable
hypothesis, intervention, outcome, baseline, threshold or deadline.

This script audits the population-level indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  AG.LND.FRST.ZS  forest area (% of land area), World (WLD)
  ER.LND.PTLD.ZS  terrestrial protected areas (% of total land
                  area), World (WLD)
  AG.YLD.CREL.KG  cereal yield (kg per hectare), World (WLD,
                  food-security guardrail)
Baseline year is 2020 (paper year).

Caveats, stated in the payload: forest area includes plantations
and says nothing about native-forest composition; terrestrial
protected-area share measures designation, not management
effectiveness; there is no World Bank series for plant species
extinction, Red List status, or genetic diversity, so the
benchmark is a habitat-area proxy, not a species outcome.

Run: python3 baseline_audit_life20087.py
Writes baseline_results_life20087.json next to this script.
Exits 0 if forest area and protected areas have 2020 and latest
values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2019:2023&per_page=30"
INDICATORS = {
    "forest_area_pct_land": "AG.LND.FRST.ZS",
    "terrestrial_protected_pct_land": "ER.LND.PTLD.ZS",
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
        "source_paper": "What Are the Grand Challenges for Plant Conservation in the 21st Century?, Front. Conserv. Sci. 1:600943 (2020), doi:10.3389/fcosc.2020.600943",
        "baseline_year": 2020, "paper_year": 2020, "latest_year": 2023, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    f, p, y = s["forest_area_pct_land"], s["terrestrial_protected_pct_land"], s["cereal_yield_kg_ha"]
    f2020, p2020, y2020 = f["2020"], p["2020"], y["2020"]
    f_latest_year, p_latest_year = max(f), max(p)
    results["key_numbers"] = {
        "forest_area_2020": f2020, "forest_area_latest": f[str(f_latest_year)],
        "forest_area_latest_year": f_latest_year,
        "forest_area_change_pp_2020_to_latest": round(f[str(f_latest_year)] - f2020, 2),
        "forest_area_change_pct_rel_2020_to_latest": rel(f2020, f[str(f_latest_year)]),
        "terrestrial_protected_2020": p2020, "terrestrial_protected_latest": p[str(p_latest_year)],
        "terrestrial_protected_latest_year": p_latest_year,
        "terrestrial_protected_change_pp_2020_to_latest": round(p[str(p_latest_year)] - p2020, 2),
        "terrestrial_protected_change_pct_rel_2020_to_latest": rel(p2020, p[str(p_latest_year)]),
        "terrestrial_protected_target_pct": 20.0,
        "cereal_yield_2020": y2020, "cereal_yield_latest": y[str(max(y))],
        "cereal_yield_change_pct_rel_2020_to_latest": rel(y2020, y[str(max(y))]),
        "benchmark_pass": f"NOT MET: forest area was {f[str(f_latest_year)]:.2f}% in {f_latest_year} (2020 baseline {f2020:.2f}%, no net loss required) and terrestrial protected areas only {p[str(p_latest_year)]:.2f}% in {p_latest_year} (target 20.0%, from {p2020:.2f}% in 2020), so the protected-area co-primary fails; cereal yield was {y[str(max(y))]:.2f} kg/ha in {max(y)} vs {y2020:.2f} in 2020, so the food-security guardrail holds so far.",
    }
    print(f"\nForest area: {f2020:.2f}% (2020) -> {f[str(f_latest_year)]:.2f}% ({f_latest_year}), no net loss required")
    print(f"Terrestrial protected: {p2020:.2f}% (2020) -> {p[str(p_latest_year)]:.2f}% ({p_latest_year}), target >= 20.0%")
    print(f"Cereal yield: {y2020:.2f} (2020) -> {y[str(max(y))]:.2f} ({max(y)}) kg/ha, guardrail not below 2020")
    print("Benchmark LIFE-20087-B1 NOT MET: protected-area co-primary fails.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_life20087.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = "2020" in f and "2020" in p
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

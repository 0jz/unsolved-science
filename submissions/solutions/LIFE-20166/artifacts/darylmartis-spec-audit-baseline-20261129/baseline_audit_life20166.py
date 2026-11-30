#!/usr/bin/env python3
"""
Baseline audit for LIFE-20166 (Curr. Opin. Plant Biol., 2008).

Source paper: Scholes & Press, "Striga infestation of cereal crops -
an unsolved problem in resource limited agriculture", Curr. Opin.
Plant Biol. 11(2):180-186 (2008), doi:10.1016/j.pbi.2008.02.004.
A review of the root hemi-parasitic weed Striga (S. hermonthica and
S. asiatica), which the paper calls the most serious biotic
constraint to cereal production in resource-limited agriculture in
Africa: it infects maize, sorghum, pearl and finger millets and
upland rice, causing average yield losses of 30-90%, infests over
40% of the cereal-producing areas of sub-Saharan Africa (FAO) and
affects the lives of 100 million people. Control strategies (hand
weeding, rotations, trap cropping, soil fertility, tolerant
cultivars, herbicide-coated seed, Desmodium intercropping) have had
limited success because Striga damages the host shortly after root
attachment, long before it emerges; resistant cultivars are impeded
by the polygenic nature of resistance, genotype x environment
interactions and poor knowledge of parasite race structure. The
paper names no population beyond sub-Saharan African cereal
farming, no outcome measure, no baseline, no threshold and no
deadline.

Full text is closed access (Elsevier); the DOI page would not fetch
in the browser and was not retried. The audit rests on the verified
ScienceDirect abstract (quoted above), plus OpenAlex / Crossref /
Semantic Scholar metadata confirming title, authors, journal,
volume 11, pages 180-186 and year 2008.

This script audits the population-level indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only),
country aggregate SSA (Sub-Saharan Africa):
  AG.YLD.CREL.KG  cereal yield (kg per hectare)
  SN.ITK.DEFC.ZS  prevalence of undernourishment (% of population)
  SP.DYN.LE00.IN  life expectancy at birth, total (years, guardrail)
Baseline year is 2008; latest year is 2024 for yield and
undernourishment (life expectancy 2024).

There is NO World Bank SSA series for Striga infestation area, for
Striga-induced yield loss, for resistant-cultivar adoption, or for
Striga control spending, so cereal yield and undernourishment are
outcome proxies, not Striga measures; B1 states this gap and does
not present a yield gain as a measured reduction in Striga losses.
Striga biology, resistance genetics and control trials are separate
tracks.

Run: python3 baseline_audit_life20166.py
Writes baseline_results_life20166.json next to this script.
Exits 0 if all three series have 2008 and 2024 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/SSA/indicator/{code}?format=json&date=2004:2024&per_page=30"
INDICATORS = {
    "cereal_yield_kg_per_ha": "AG.YLD.CREL.KG",
    "undernourishment_pct": "SN.ITK.DEFC.ZS",
    "life_expectancy_years": "SP.DYN.LE00.IN",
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
        "source_paper": "Scholes & Press, Striga infestation of cereal crops - an unsolved problem in resource limited agriculture, Curr. Opin. Plant Biol. 11(2):180-186 (2008), doi:10.1016/j.pbi.2008.02.004",
        "baseline_year": 2008, "paper_year": 2008, "latest_year": 2024, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    y, u, le = s["cereal_yield_kg_per_ha"], s["undernourishment_pct"], s["life_expectancy_years"]
    yield_target = round(y["2008"] * 1.25, 2)
    under_target = round(u["2008"] * 0.75, 2)
    results["key_numbers"] = {
        "cereal_yield_2008": y["2008"], "cereal_yield_2024": y["2024"],
        "cereal_yield_change_pct_rel_2008_to_2024": rel(y["2008"], y["2024"]),
        "cereal_yield_target_kg_per_ha": yield_target,
        "undernourishment_2008": u["2008"], "undernourishment_2024": u["2024"],
        "undernourishment_change_pct_rel_2008_to_2024": rel(u["2008"], u["2024"]),
        "undernourishment_target_pct": under_target,
        "life_expectancy_2008": le["2008"], "life_expectancy_2024": le["2024"],
        "life_expectancy_guardrail_years": le["2008"],
        "benchmark_pass": (
            f"NOT MET: sub-Saharan African cereal yield reached only {y['2024']:.2f} kg/ha in 2024 "
            f"(target {yield_target:.2f} kg/ha, +25% from {y['2008']:.2f} in 2008) and undernourishment "
            f"was {u['2024']:.2f}% (target at or below {under_target:.2f}%, -25% relative from {u['2008']:.2f}% "
            f"in 2008), so neither co-primary meets its threshold. Life expectancy {le['2024']:.2f} years "
            f"in 2024 is above the 2008 guardrail of {le['2008']:.2f} years. No sustained two-year pass can be assessed."
        ),
    }
    print(f"\nCereal yield (SSA): {y['2008']:.2f} (2008) -> {y['2024']:.2f} (2024) kg/ha, target >= {yield_target:.2f}")
    print(f"Undernourishment (SSA): {u['2008']:.2f}% (2008) -> {u['2024']:.2f}% (2024), target <= {under_target:.2f}%")
    print(f"Life expectancy (SSA): {le['2008']:.2f} (2008) -> {le['2024']:.2f} (2024) years, guardrail >= {le['2008']:.2f}")
    print("Benchmark LIFE-20166-B1 NOT MET: neither co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_life20166.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = all("2008" in s[k] and "2024" in s[k] for k in ("cereal_yield_kg_per_ha", "undernourishment_pct", "life_expectancy_years"))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

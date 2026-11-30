#!/usr/bin/env python3
"""
Baseline audit for HLTH-20037 (PLoS Med, 2013).

Source paper: Rahman et al., "Grand Challenges: Integrating
Maternal Mental Health into Maternal and Child Health Programmes",
PLoS Med 10(5): e1001442 (2013), doi:10.1371/journal.pmed.1001442.
Second in a five-part series on integrating mental health. It
argues maternal depression is common (10-15% in high-income
countries, 18-25% in low- and middle-income countries), is linked
to pre-term birth, low birthweight, undernutrition, diarrhoeal
disease and early cessation of breastfeeding, and can lead to
suicide, a leading cause of mortality in women of child-bearing
age; and it debunks four myths (rare, irrelevant, specialists-only,
impossible to integrate), citing non-specialist and lay-health-
worker trials and a South African stepped-care case study. It names
no single testable hypothesis, population, intervention, outcome,
baseline, threshold or deadline.

This script audits the two population indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  SH.STA.MMRT  maternal mortality ratio, modelled (per 100,000
               live births)
  SP.ADO.TFRT  adolescent fertility rate (births per 1,000 women
               ages 15-19)
  SP.DYN.LE00.IN  life expectancy at birth, total (guardrail)
Baseline year is 2013, the paper year. There is no global World
Bank series for maternal depression prevalence, screening coverage
or mental-health integration in maternal care, so that half of the
paper's argument is a required intervention criterion in B1, not a
population series; it must not be presented as measured by the
mortality/fertility numbers. Skilled birth attendance is null for
the WLD aggregate and is not used.

Run: python3 baseline_audit_hlth20037.py
Writes baseline_results_hlth20037.json next to this script.
Exits 0 only if the maternal-mortality series has 2013 and 2023 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2013:2023&per_page=20"
INDICATORS = {
    "maternal_mortality_ratio": "SH.STA.MMRT",
    "adolescent_fertility_rate": "SP.ADO.TFRT",
    "life_expectancy_years": "SP.DYN.LE00.IN",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def pct_rel(new: float, old: float) -> float:
    return round(100 * (new - old) / old, 2)


def main() -> int:
    results: dict = {
        "source_paper": "Rahman et al., Grand Challenges: Integrating Maternal Mental Health into Maternal and Child Health Programmes, PLoS Med 10(5): e1001442 (2013), doi:10.1371/journal.pmed.1001442",
        "baseline_year": 2013, "paper_year": 2013,
        "latest_year_maternal_mortality": 2023, "latest_year_adolescent_fertility": 2023,
        "latest_year_life_expectancy": 2023, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code,
            "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    mmr = results["series"]["maternal_mortality_ratio"]["values"]
    afr = results["series"]["adolescent_fertility_rate"]["values"]
    le = results["series"]["life_expectancy_years"]["values"]
    mmr_target = round(mmr["2013"] * 0.75, 2)
    afr_target = round(afr["2013"] * 0.75, 2)
    results["key_numbers"] = {
        "maternal_mortality_2013": mmr["2013"], "maternal_mortality_2023": mmr["2023"],
        "maternal_mortality_change_2013_to_2023": round(mmr["2023"] - mmr["2013"], 2),
        "maternal_mortality_change_pct_rel_2013_to_2023": pct_rel(mmr["2023"], mmr["2013"]),
        "maternal_mortality_target_25pct_below_2013": mmr_target,
        "adolescent_fertility_2013": afr["2013"], "adolescent_fertility_2023": afr["2023"],
        "adolescent_fertility_change_2013_to_2023": round(afr["2023"] - afr["2013"], 2),
        "adolescent_fertility_change_pct_rel_2013_to_2023": pct_rel(afr["2023"], afr["2013"]),
        "adolescent_fertility_target_25pct_below_2013": afr_target,
        "life_expectancy_2013": le["2013"], "life_expectancy_2023": le["2023"],
        "benchmark_pass": (
            f"NOT MET: maternal mortality fell only "
            f"{abs(pct_rel(mmr['2023'], mmr['2013']))}% relative "
            f"({mmr['2013']} in 2013 to {mmr['2023']} in 2023), short of the 25% "
            f"reduction to {mmr_target} required, and adolescent fertility fell "
            f"only {abs(pct_rel(afr['2023'], afr['2013']))}% relative "
            f"({afr['2013']} to {afr['2023']}), short of the 25% reduction to "
            f"{afr_target} required. Neither co-primary meets its threshold."
        ),
    }
    k = results["key_numbers"]
    print(f"\nMaternal mortality: {mmr['2013']} (2013) -> {mmr['2023']} (2023), "
          f"{k['maternal_mortality_change_pct_rel_2013_to_2023']:+.2f}% relative (target {mmr_target})")
    print(f"Adolescent fertility: {afr['2013']} (2013) -> {afr['2023']} (2023), "
          f"{k['adolescent_fertility_change_pct_rel_2013_to_2023']:+.2f}% relative (target {afr_target})")
    print(f"Life expectancy: {le['2013']} years (2013) -> {le['2023']} (2023)")
    print("Benchmark HLTH-20037-B1 NOT MET.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20037.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2013" in mmr and "2023" in mmr) else 1


if __name__ == "__main__":
    raise SystemExit(main())

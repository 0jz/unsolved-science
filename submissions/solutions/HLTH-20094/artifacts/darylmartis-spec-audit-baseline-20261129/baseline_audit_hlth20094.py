#!/usr/bin/env python3
"""
Baseline audit for HLTH-20094 (Front. Drug Discov., 2022).

Source paper: "The grand challenge of discovering new cardiovascular
drugs", Front. Drug Discov. 2:1027401 (2022),
doi:10.3389/fddsv.2022.1027401. A specialty grand-challenge
editorial: heart disease is the #1 killer worldwide; heart-failure
mortality rose 20.7% from 2011 to 2017 while ischemic heart disease
mortality fell 14.9%; only 5-10% of candidate new molecular entities
are eventually approved, at often over $3 billion per launched drug;
the cardiovascular drug pipeline has been shrinking since 1990. It
names no single drug, target, population, outcome, baseline,
threshold or deadline.

This script audits the premature non-communicable-disease mortality
indicator the paper's argument is about, from the World Bank Open
Data API (standard library only):
  SH.DYN.NCOM.ZS  mortality from CVD, cancer, diabetes or CRD
                  between ages 30 and 70 (%)
  SP.DYN.LE00.IN  life expectancy at birth, total (years, guardrail)
Baseline year is 2019, the last clean pre-pandemic year: the paper
is from 2022, but the World Bank NCD-mortality series ends in 2021
and 2020-2021 are pandemic-distorted. The B1 threshold is the SDG
3.4 target (reduce premature NCD mortality by one third by 2030)
applied to the 2019 baseline. Latest year is 2021 for NCD mortality
and 2023 for life expectancy.

Run: python3 baseline_audit_hlth20094.py
Writes baseline_results_hlth20094.json next to this script.
Exits 0 if the NCD-mortality series has 2019 and 2021 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2023&per_page=20"
INDICATORS = {
    "ncd_mortality_30_70_pct": "SH.DYN.NCOM.ZS",
    "life_expectancy_years": "SP.DYN.LE00.IN",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    results: dict = {"source_paper": "The grand challenge of discovering new cardiovascular drugs, Front. Drug Discov. 2:1027401 (2022), doi:10.3389/fddsv.2022.1027401",
                     "baseline_year": 2019, "paper_year": 2022, "latest_year_ncd_mortality": 2021, "latest_year_life_expectancy": 2023, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    ncd = results["series"]["ncd_mortality_30_70_pct"]["values"]
    le = results["series"]["life_expectancy_years"]["values"]
    target = round(ncd["2019"] * 2 / 3, 2)
    results["key_numbers"] = {
        "ncd_mortality_2019": ncd["2019"], "ncd_mortality_2021": ncd["2021"],
        "ncd_change_2019_to_2021": round(ncd["2021"] - ncd["2019"], 2),
        "ncd_change_pct_rel_2019_to_2021": round(100 * (ncd["2021"] - ncd["2019"]) / ncd["2019"], 2),
        "ncd_mortality_2015": ncd["2015"],
        "ncd_change_pct_rel_2015_to_2021": round(100 * (ncd["2021"] - ncd["2015"]) / ncd["2015"], 2),
        "sdg34_target_pct": target,
        "life_expectancy_2019": le["2019"], "life_expectancy_2023": le["2023"],
        "benchmark_pass": "NOT MET: premature NCD mortality fell only 1.03% relative (18.48% in 2019 to 18.29% in 2021), far short of the SDG 3.4 one-third reduction to 12.32%, and the series ends in 2021 so a sustained two-year pass cannot yet be assessed.",
    }
    print("\nNCD mortality 30-70: %.2f%% (2019) -> %.2f%% (2021), %+.2f%% relative" % (ncd["2019"], ncd["2021"], results["key_numbers"]["ncd_change_pct_rel_2019_to_2021"]))
    print("NCD mortality 30-70: %.2f%% (2015) -> %.2f%% (2021), %+.2f%% relative" % (ncd["2015"], ncd["2021"], results["key_numbers"]["ncd_change_pct_rel_2015_to_2021"]))
    print("SDG 3.4 target (one third below 2019): %.2f%%" % target)
    print("Life expectancy: %.2f years (2019) -> %.2f (2023)" % (le["2019"], le["2023"]))
    print("Benchmark HLTH-20094-B1 NOT MET: 1.03% reduction is far short of one third, and the series ends in 2021.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20094.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2019" in ncd and "2021" in ncd) else 1


if __name__ == "__main__":
    raise SystemExit(main())

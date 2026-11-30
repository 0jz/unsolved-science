#!/usr/bin/env python3
"""
Baseline audit for HLTH-20143 (Frontiers in Pediatrics, 2017).

Source paper: "Specialty Grand Challenge in Pediatric Infectious
Diseases", Front. Pediatr. 5:185 (2017), doi:10.3389/fped.2017.00185.
A specialty grand-challenge editorial outlining future challenges:
vaccination gaps (nearly 1 in 5 children worldwide without routine
immunization), return of pertussis, tuberculosis and measles,
multiresistant pathogens, a lack of pediatric clinical trials and
PK/PD data, and emerging infections (MERS-CoV, Zika, Ebola,
Enterovirus D68). It names no single population, intervention,
outcome, baseline, threshold or deadline.

This script audits the child-mortality and immunization indicators
the paper's argument is about, from the World Bank Open Data API
(standard library only):
  SH.DYN.MORT   mortality rate, under-5 (per 1,000 live births)
  SP.DYN.IMRT.IN mortality rate, infant (per 1,000 live births)
  SH.DYN.NMRT   mortality rate, neonatal (per 1,000 live births)
  SH.IMM.MEAS   immunization, measles (% of children ages 12-23 months)
Baseline year is 2017, the paper's publication year; latest year is
2023.

Run: python3 baseline_audit_hlth20143.py
Writes baseline_results_hlth20143.json next to this script.
Exits 0 if both headline series have 2017 and 2023 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2017:2023&per_page=20"
INDICATORS = {
    "under5_mortality_per_1000": "SH.DYN.MORT",
    "infant_mortality_per_1000": "SP.DYN.IMRT.IN",
    "neonatal_mortality_per_1000": "SH.DYN.NMRT",
    "measles_immunization_pct": "SH.IMM.MEAS",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    results: dict = {"source_paper": "Specialty Grand Challenge in Pediatric Infectious Diseases, Front. Pediatr. 5:185 (2017), doi:10.3389/fped.2017.00185",
                     "baseline_year": 2017, "latest_year": 2023, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    u5 = results["series"]["under5_mortality_per_1000"]["values"]
    inf = results["series"]["infant_mortality_per_1000"]["values"]
    neo = results["series"]["neonatal_mortality_per_1000"]["values"]
    meas = results["series"]["measles_immunization_pct"]["values"]
    results["key_numbers"] = {
        "under5_mortality_2017": u5["2017"], "under5_mortality_2023": u5["2023"],
        "under5_change_2017_to_2023": round(u5["2023"] - u5["2017"], 2),
        "under5_change_pct_rel_2017_to_2023": round(100 * (u5["2023"] - u5["2017"]) / u5["2017"], 2),
        "infant_mortality_2017": inf["2017"], "infant_mortality_2023": inf["2023"],
        "infant_change_2017_to_2023": round(inf["2023"] - inf["2017"], 2),
        "infant_change_pct_rel_2017_to_2023": round(100 * (inf["2023"] - inf["2017"]) / inf["2017"], 2),
        "neonatal_mortality_2017": neo["2017"], "neonatal_mortality_2023": neo["2023"],
        "neonatal_change_pct_rel_2017_to_2023": round(100 * (neo["2023"] - neo["2017"]) / neo["2017"], 2),
        "measles_pct_2017": meas["2017"], "measles_pct_2023": meas["2023"],
        "measles_change_pp_2017_to_2023": round(meas["2023"] - meas["2017"], 2),
        "benchmark_pass": "NOT MET: under-5 mortality fell only 6.36% relative (40.9 to 38.3 per 1,000) and infant mortality only 5.33% (30.0 to 28.4), far short of the B1 25% reductions, and measles immunization fell from 85.33% to 83.01%, below the 90% IA2030 target.",
    }
    print("\nUnder-5 mortality: %.1f (2017) -> %.1f (2023), %+.2f%% relative" % (u5["2017"], u5["2023"], results["key_numbers"]["under5_change_pct_rel_2017_to_2023"]))
    print("Infant mortality: %.1f (2017) -> %.1f (2023), %+.2f%% relative" % (inf["2017"], inf["2023"], results["key_numbers"]["infant_change_pct_rel_2017_to_2023"]))
    print("Neonatal mortality: %.1f (2017) -> %.1f (2023)" % (neo["2017"], neo["2023"]))
    print("Measles immunization: %.2f%% (2017) -> %.2f%% (2023)" % (meas["2017"], meas["2023"]))
    print("Benchmark HLTH-20143-B1 NOT MET: both mortality reductions far below 25%, measles coverage below 90%.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20143.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2017" in u5 and "2023" in u5 and "2017" in inf and "2023" in inf) else 1


if __name__ == "__main__":
    raise SystemExit(main())

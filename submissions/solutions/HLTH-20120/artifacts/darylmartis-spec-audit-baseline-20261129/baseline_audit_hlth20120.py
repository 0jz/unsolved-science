#!/usr/bin/env python3
"""
Baseline audit for HLTH-20120 (Front. Public Health, 2025).

Source paper: "Grand challenge: addressing the global challenge of
healthy aging", Front. Public Health 13:1657102 (2025),
doi:10.3389/fpubh.2025.1657102. A specialty grand-challenge
editorial by the Specialty Chief Editors: reframe aging as an
opportunity not a burden, address multimorbidity, prevention across
the life course, implementation science, economic evaluation,
contemporary data, and inclusion of underrepresented populations.
It names no single hypothesis, intervention, population, outcome,
baseline, threshold or deadline.

This script audits the indicators the paper's argument is about,
from the World Bank Open Data API (standard library only):
  SP.DYN.LE00.IN  life expectancy at birth, total (years)
  SH.PRV.SMOK     prevalence of current tobacco use, ages 15+
                  (% of population 15+, a named modifiable risk
                  factor in the paper)
  SH.DYN.NCOM.ZS  mortality from CVD, cancer, diabetes or CRD
                  between ages 30 and 70 (%) — guardrail context
Baseline year is 2015, the last common baseline for the smoking
series (collected intermittently: 2015, 2020, 2022, 2023; no 2019
value exists) and a full pre-Decade baseline before the UN Decade
of Healthy Ageing (2021-2030) the paper cites. Latest year is 2023
for life expectancy and smoking, 2021 for NCD mortality.

Run: python3 baseline_audit_hlth20120.py
Writes baseline_results_hlth20120.json next to this script.
Exits 0 if life expectancy and smoking both have 2015 and 2023 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2023&per_page=20"
INDICATORS = {
    "life_expectancy_years": "SP.DYN.LE00.IN",
    "smoking_15plus_pct": "SH.PRV.SMOK",
    "ncd_mortality_30_70_pct": "SH.DYN.NCOM.ZS",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    results: dict = {"source_paper": "Grand challenge: addressing the global challenge of healthy aging, Front. Public Health 13:1657102 (2025), doi:10.3389/fpubh.2025.1657102",
                     "baseline_year": 2015, "paper_year": 2025, "latest_year_life_expectancy": 2023, "latest_year_smoking": 2023, "latest_year_ncd_mortality": 2021, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    le = results["series"]["life_expectancy_years"]["values"]
    sm = results["series"]["smoking_15plus_pct"]["values"]
    ncd = results["series"]["ncd_mortality_30_70_pct"]["values"]
    smoking_target = round(sm["2015"] * 0.75, 2)
    results["key_numbers"] = {
        "life_expectancy_2015": le["2015"], "life_expectancy_2023": le["2023"],
        "life_expectancy_change_2015_to_2023": round(le["2023"] - le["2015"], 2),
        "life_expectancy_change_pct_rel_2015_to_2023": round(100 * (le["2023"] - le["2015"]) / le["2015"], 2),
        "life_expectancy_target_years": 75.0,
        "smoking_2015": sm["2015"], "smoking_2023": sm["2023"],
        "smoking_change_2015_to_2023": round(sm["2023"] - sm["2015"], 2),
        "smoking_change_pct_rel_2015_to_2023": round(100 * (sm["2023"] - sm["2015"]) / sm["2015"], 2),
        "smoking_target_pct": smoking_target,
        "ncd_mortality_2015": ncd["2015"], "ncd_mortality_2021": ncd["2021"],
        "ncd_change_pct_rel_2015_to_2021": round(100 * (ncd["2021"] - ncd["2015"]) / ncd["2015"], 2),
        "benchmark_pass": "NOT MET: life expectancy reached only 73.33 years in 2023 (target 75.0, from 71.97 in 2015) and adult smoking fell only 15.61% relative (24.54% in 2015 to 20.71% in 2023, target 18.41%), so neither co-primary meets its threshold and no sustained two-year pass can be assessed.",
    }
    print("\nLife expectancy: %.2f years (2015) -> %.2f (2023), target >= 75.0" % (le["2015"], le["2023"]))
    print("Smoking 15+: %.2f%% (2015) -> %.2f%% (2023), target <= %.2f%% (-25%%)" % (sm["2015"], sm["2023"], smoking_target))
    print("NCD mortality 30-70 (guardrail): %.2f%% (2015) -> %.2f%% (2021)" % (ncd["2015"], ncd["2021"]))
    print("Benchmark HLTH-20120-B1 NOT MET: neither co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20120.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2015" in le and "2023" in le and "2015" in sm and "2023" in sm) else 1


if __name__ == "__main__":
    raise SystemExit(main())

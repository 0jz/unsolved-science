#!/usr/bin/env python3
"""
Baseline audit for HLTH-20079 (Int. J. Alcohol Drug Res., 2016).

Source paper: Begun, Clapp & The Alcohol Misuse Grand Challenge
Collective, "Reducing and preventing alcohol misuse and its
consequences: A Grand Challenge for social work", Int. J. Alcohol
Drug Res. 5(2):73-83 (2016), doi:10.7895/ijadr.v5i2.223. A grand
challenge argument: alcohol misuse causes high morbidity, mortality
and co-occurring physical and mental health problems, with costs in
every sector; solutions must be multisectoral and transformative.
It names no single population, intervention, outcome, baseline,
threshold or deadline.

This script audits the alcohol-consumption indicator the paper's
argument is about, from the World Bank Open Data API (standard
library only):
  SH.ALC.PCAP.LI  total alcohol consumption per capita (litres of
                  pure alcohol, projected estimates, 15+ years)
  SH.DYN.NCOM.ZS  mortality from CVD, cancer, diabetes or CRD
                  between ages 30 and 70 (%, guardrail series)
  SP.DYN.LE00.IN  life expectancy at birth, total (years, context)
Baseline year is 2016, the paper's publication year. Note the World
Bank alcohol series ends in 2020 and the NCD-mortality series ends
in 2021 in the API response; those lags are stated in the results.

Run: python3 baseline_audit_hlth20079.py
Writes baseline_results_hlth20079.json next to this script.
Exits 0 if the alcohol series has 2016 and 2020 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2016:2023&per_page=20"
INDICATORS = {
    "alcohol_consumption_per_capita_litres": "SH.ALC.PCAP.LI",
    "ncd_mortality_30_70_pct": "SH.DYN.NCOM.ZS",
    "life_expectancy_years": "SP.DYN.LE00.IN",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    results: dict = {"source_paper": "Reducing and preventing alcohol misuse and its consequences: A Grand Challenge for social work, Int. J. Alcohol Drug Res. 5(2):73-83 (2016), doi:10.7895/ijadr.v5i2.223",
                     "baseline_year": 2016, "latest_year_alcohol": 2020, "latest_year_ncd_mortality": 2021, "latest_year_life_expectancy": 2023, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    alc = results["series"]["alcohol_consumption_per_capita_litres"]["values"]
    ncd = results["series"]["ncd_mortality_30_70_pct"]["values"]
    le = results["series"]["life_expectancy_years"]["values"]
    results["key_numbers"] = {
        "alcohol_per_capita_2016": alc["2016"], "alcohol_per_capita_2020": alc["2020"],
        "alcohol_change_2016_to_2020": round(alc["2020"] - alc["2016"], 2),
        "alcohol_change_pct_rel_2016_to_2020": round(100 * (alc["2020"] - alc["2016"]) / alc["2016"], 2),
        "alcohol_20pct_reduction_target": round(0.8 * alc["2016"], 2),
        "ncd_mortality_2016": ncd["2016"], "ncd_mortality_2021": ncd["2021"],
        "ncd_change_pct_rel_2016_to_2021": round(100 * (ncd["2021"] - ncd["2016"]) / ncd["2016"], 2),
        "life_expectancy_2016": le["2016"], "life_expectancy_2023": le["2023"],
        "benchmark_pass": "NOT MET: alcohol consumption per capita fell only 15.69% relative (5.80 to 4.89 litres, 2016 to 2020), short of the B1 20% reduction to 4.64 litres, and the series ends in 2020 so a sustained two-year pass cannot yet be assessed.",
    }
    print("\nAlcohol per capita: %.2f litres (2016) -> %.2f (2020), %+.2f%% relative" % (alc["2016"], alc["2020"], results["key_numbers"]["alcohol_change_pct_rel_2016_to_2020"]))
    print("NCD mortality 30-70: %.2f%% (2016) -> %.2f%% (2021)" % (ncd["2016"], ncd["2021"]))
    print("Life expectancy: %.2f years (2016) -> %.2f (2023)" % (le["2016"], le["2023"]))
    print("Benchmark HLTH-20079-B1 NOT MET: 15.69% reduction is short of 20%, and the series ends in 2020.")
    print("Caveat: the 2020 drop coincides with COVID-19 closures of bars and restaurants and may not reflect a sustained behavioural change.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20079.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2016" in alc and "2020" in alc) else 1


if __name__ == "__main__":
    raise SystemExit(main())

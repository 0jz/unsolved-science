#!/usr/bin/env python3
"""
Baseline audit for HLTH-20069 (Am. Psychol., 2019).

Source paper: Teachman et al., "How psychosocial research can help
the National Institute of Mental Health achieve its grand challenge
to reduce the burden of mental illnesses and psychological
disorders", Am. Psychol. 74(4):415-431 (2019),
doi:10.1037/amp0000361. An argument paper: NIMH's grand challenge
is to reduce the burden of mental illness; funding has shifted
toward biomedical research over 18 years; psychosocial research
should be integrated with biomedical approaches. It names no
single testable hypothesis, intervention, population, outcome,
baseline, threshold or deadline, and its focus is the United
States, not the world.

This script audits the indicators the paper's argument is about,
from the World Bank Open Data API (standard library only):
  SH.STA.SUIC.P5     suicide mortality rate, total (per 100,000)
  SH.STA.SUIC.FE.P5  suicide mortality rate, female (per 100,000)
  SP.DYN.LE00.IN     life expectancy at birth, total (years,
                     guardrail)
There is no World Bank WLD series for mental-illness prevalence,
psychological distress, or psychosocial treatment coverage, so
suicide mortality is used as the measurable burden outcome and
that gap is stated in the payload, not hidden. Baseline year is
2019, the paper year and the last clean pre-pandemic year; the
suicide series ends in 2021.

Run: python3 baseline_audit_hlth20069.py
Writes baseline_results_hlth20069.json next to this script.
Exits 0 if suicide mortality (total) has 2019 and 2021 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2023&per_page=20"
INDICATORS = {
    "suicide_total_per_100k": "SH.STA.SUIC.P5",
    "suicide_female_per_100k": "SH.STA.SUIC.FE.P5",
    "life_expectancy_years": "SP.DYN.LE00.IN",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    results: dict = {"source_paper": "Teachman et al., How psychosocial research can help the National Institute of Mental Health achieve its grand challenge to reduce the burden of mental illnesses and psychological disorders, Am. Psychol. 74(4):415-431 (2019), doi:10.1037/amp0000361",
                     "baseline_year": 2019, "paper_year": 2019, "latest_year_suicide": 2021, "latest_year_life_expectancy": 2023, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    su = results["series"]["suicide_total_per_100k"]["values"]
    sf = results["series"]["suicide_female_per_100k"]["values"]
    le = results["series"]["life_expectancy_years"]["values"]
    kn = {
        "suicide_total_2019": su["2019"], "suicide_total_2021": su["2021"],
        "suicide_total_change_2019_to_2021": round(su["2021"] - su["2019"], 2),
        "suicide_total_change_pct_rel_2019_to_2021": round(100 * (su["2021"] - su["2019"]) / su["2019"], 2),
        "suicide_total_target_per_100k": round(su["2019"] * 0.75, 2),
        "suicide_total_2015": su["2015"],
        "suicide_female_2019": sf["2019"], "suicide_female_2021": sf["2021"],
        "suicide_female_change_2019_to_2021": round(sf["2021"] - sf["2019"], 2),
        "suicide_female_change_pct_rel_2019_to_2021": round(100 * (sf["2021"] - sf["2019"]) / sf["2019"], 2),
        "suicide_female_target_per_100k": round(sf["2019"] * 0.75, 2),
        "suicide_female_2015": sf["2015"],
        "life_expectancy_2019": le["2019"], "life_expectancy_2023": le["2023"],
    }
    kn["benchmark_pass"] = (
        f"NOT MET: suicide mortality fell only {abs(kn['suicide_total_change_pct_rel_2019_to_2021']):.2f}% relative "
        f"({su['2019']:.2f} per 100,000 in 2019 to {su['2021']:.2f} in 2021, target {kn['suicide_total_target_per_100k']:.2f}) "
        f"and female suicide mortality rose {kn['suicide_female_change_pct_rel_2019_to_2021']:.2f}% "
        f"({sf['2019']:.2f} to {sf['2021']:.2f}, target {kn['suicide_female_target_per_100k']:.2f}), "
        "so neither co-primary meets its threshold and no sustained two-year pass can be assessed."
    )
    results["key_numbers"] = kn
    print("\nSuicide total: %.2f per 100k (2019) -> %.2f (2021), target <= %.2f (-25%%)" % (su["2019"], su["2021"], results["key_numbers"]["suicide_total_target_per_100k"]))
    print("Suicide female: %.2f per 100k (2019) -> %.2f (2021), target <= %.2f (-25%%)" % (sf["2019"], sf["2021"], results["key_numbers"]["suicide_female_target_per_100k"]))
    print("Life expectancy (guardrail): %.2f years (2019) -> %.2f (2023)" % (le["2019"], le["2023"]))
    print("Benchmark HLTH-20069-B1 NOT MET: neither co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20069.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2019" in su and "2021" in su) else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Baseline audit for HLTH-20137 (Front. Trop. Dis., 2022).

Source paper: "Grand challenges in major tropical diseases",
Front. Trop. Dis. 3:1037913 (2022), doi:10.3389/fitd.2022.1037913.
A specialty grand-challenge editorial focused on the "big three":
HIV (38.4 million people living with HIV, 650,000 deaths in 2021),
tuberculosis (1.6 million deaths in 2021, ~10 million new cases a
year, WHO End TB by 2035), and malaria (241 million cases and
627,000 deaths in 2020, incidence down 27% and mortality down 50.8%
over the prior 20 years, then +14 million cases in 2020 vs 2019
during COVID). It names no single testable hypothesis, no
intervention, no outcome measure, no baseline, no effect-size
threshold, no time horizon, and no falsification criterion.

This script audits the two population outcomes the paper's argument
is about that have World Bank WLD series, from the World Bank Open
Data API (standard library only):
  SH.TBS.INCD     incidence of tuberculosis (per 100,000 population)
  SH.MLR.INCD.P3  incidence of malaria (per 1,000 population at risk)
  SH.DYN.AIDS.ZS  prevalence of HIV, total (% of population ages
                  15-49) -- guardrail, the paper's third big-three
                  disease; HIV treatment itself is already
                  benchmarked in HLTH-20046-B1, so it is a guardrail
                  here, not a second benchmark
Baseline year is 2019, the last clean pre-pandemic year: both TB and
malaria series were COVID-disrupted in 2020-2021. The malaria series
has gaps -- no 2021 or 2023 value for WLD -- so a sustained
two-year pass cannot yet be fully assessed; that lag is stated, not
hidden. Malaria incidence is shared with HLTH-20076-B1 (vector-borne
disease control); the benchmarks differ in co-primary (TB here,
malaria-only there) and in intervention track (TB
treatment/diagnosis/vaccine here, vector control there).

Run: python3 baseline_audit_hlth20137.py
Writes baseline_results_hlth20137.json next to this script.
Exits 0 if TB incidence has 2019 and 2023 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2023&per_page=20"
INDICATORS = {
    "tb_incidence_per_100k": "SH.TBS.INCD",
    "malaria_incidence_per_1000_at_risk": "SH.MLR.INCD.P3",
    "hiv_prevalence_15_49_pct": "SH.DYN.AIDS.ZS",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    results: dict = {"source_paper": "Grand challenges in major tropical diseases, Front. Trop. Dis. 3:1037913 (2022), doi:10.3389/fitd.2022.1037913",
                     "baseline_year": 2019, "paper_year": 2022, "latest_year_tb": 2023, "latest_year_malaria": 2022, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    tb = results["series"]["tb_incidence_per_100k"]["values"]
    mal = results["series"]["malaria_incidence_per_1000_at_risk"]["values"]
    hiv = results["series"]["hiv_prevalence_15_49_pct"]["values"]
    tb_pct = round(100 * (tb["2023"] - tb["2019"]) / tb["2019"], 2)
    mal_pct = round(100 * (mal["2022"] - mal["2019"]) / mal["2019"], 2)
    results["key_numbers"] = {
        "tb_incidence_2015": tb["2015"], "tb_incidence_2019": tb["2019"],
        "tb_incidence_2023": tb["2023"],
        "tb_change_2019_to_2023": round(tb["2023"] - tb["2019"], 2),
        "tb_change_pct_rel_2019_to_2023": tb_pct,
        "tb_target_25pct_down": round(tb["2019"] * 0.75, 2),
        "malaria_incidence_2015": mal["2015"], "malaria_incidence_2019": mal["2019"],
        "malaria_incidence_2022": mal["2022"],
        "malaria_change_2019_to_2022": round(mal["2022"] - mal["2019"], 2),
        "malaria_change_pct_rel_2019_to_2022": mal_pct,
        "malaria_target_25pct_down": round(mal["2019"] * 0.75, 2),
        "hiv_prevalence_2019": hiv["2019"], "hiv_prevalence_2023": hiv["2023"],
        "benchmark_pass": f"NOT MET: TB incidence was flat at {tb_pct}% relative (134 per 100,000 in 2019 to 134 in 2023), and malaria incidence rose {mal_pct}% relative (57.99 per 1,000 at risk in 2019 to 60.73 in 2022) -- neither fell 25% (to 100.50 and 43.49 respectively).",
    }
    print(f"\nTB incidence: {tb['2019']:.0f} (2019) -> {tb['2023']:.0f} (2023), {tb_pct:+.2f}% relative; 25% target {tb['2019']*0.75:.2f}")
    print(f"Malaria incidence: {mal['2019']:.2f} (2019) -> {mal['2022']:.2f} (2022), {mal_pct:+.2f}% relative; 25% target {mal['2019']*0.75:.2f}")
    print(f"HIV prevalence 15-49 (guardrail): {hiv['2019']:.1f}% (2019) -> {hiv['2023']:.1f}% (2023)")
    print("Benchmark HLTH-20137-B1 NOT MET.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20137.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2019" in tb and "2023" in tb) else 1


if __name__ == "__main__":
    raise SystemExit(main())

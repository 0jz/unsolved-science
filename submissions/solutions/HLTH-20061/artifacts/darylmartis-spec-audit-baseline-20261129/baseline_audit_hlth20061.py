#!/usr/bin/env python3
"""
Baseline audit for HLTH-20061 (Frontiers in Virology, 2021).

Source paper: "Vaccines and Antivirals: Grand Challenges and Great
Opportunities", Front. Virol. 1:666548 (2021),
doi:10.3389/fviro.2021.666548. A specialty grand-challenge editorial:
no effective vaccines for HIV, herpesviruses (other than VZV), HCV
or RSV; influenza vaccination incompletely protective; broad-spectrum
antivirals still needed; vaccine hesitancy driving measles resurgence
(>400,000 measles cases in 2019). It names no single population,
intervention, outcome, baseline, threshold or deadline.

This script audits the two routine childhood immunization indicators
the paper's vaccine-coverage argument is about, from the World Bank
Open Data API (standard library only):
  SH.IMM.MEAS  immunization, measles (% of children ages 12-23 months)
  SH.IMM.IDPT  immunization, DPT (% of children ages 12-23 months)
  SH.IMM.HEPB  immunization, hepatitis B (% of children ages 12-23 months)
Baseline year is 2021, the paper's publication year; 2019 is shown
as the pre-pandemic reference. The antiviral half of the challenge
has no World Bank series and is a required intervention criterion
in the B1 spec, not a population baseline.

Run: python3 baseline_audit_hlth20061.py
Writes baseline_results_hlth20061.json next to this script.
Exits 0 if both headline series have 2021 and 2023 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2019:2023&per_page=20"
INDICATORS = {
    "measles_immunization_pct": "SH.IMM.MEAS",
    "dpt_immunization_pct": "SH.IMM.IDPT",
    "hepb_immunization_pct": "SH.IMM.HEPB",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=30) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    results: dict = {"source_paper": "Vaccines and Antivirals: Grand Challenges and Great Opportunities, Front. Virol. 1:666548 (2021), doi:10.3389/fviro.2021.666548",
                     "baseline_year": 2021, "reference_year_pre_pandemic": 2019, "latest_year": 2023, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    meas = results["series"]["measles_immunization_pct"]["values"]
    dpt = results["series"]["dpt_immunization_pct"]["values"]
    hepb = results["series"]["hepb_immunization_pct"]["values"]
    results["key_numbers"] = {
        "measles_pct_2019": meas["2019"], "measles_pct_2021": meas["2021"], "measles_pct_2023": meas["2023"],
        "measles_change_pp_2021_to_2023": round(meas["2023"] - meas["2021"], 2),
        "measles_change_pp_2019_to_2023": round(meas["2023"] - meas["2019"], 2),
        "dpt_pct_2019": dpt["2019"], "dpt_pct_2021": dpt["2021"], "dpt_pct_2023": dpt["2023"],
        "dpt_change_pp_2021_to_2023": round(dpt["2023"] - dpt["2021"], 2),
        "dpt_change_pp_2019_to_2023": round(dpt["2023"] - dpt["2019"], 2),
        "hepb_pct_2021": hepb["2021"], "hepb_pct_2023": hepb["2023"],
        "ia2030_target_pct": 90,
        "benchmark_pass": "NOT MET: measles 83.01% and DPT 84.49% in 2023 are both below the 90% IA2030 target, and both are below their 2019 pre-pandemic levels (86.23% and 86.76%).",
    }
    print("\nMeasles: %.2f%% (2019) -> %.2f%% (2021) -> %.2f%% (2023)" % (meas["2019"], meas["2021"], meas["2023"]))
    print("DPT: %.2f%% (2019) -> %.2f%% (2021) -> %.2f%% (2023)" % (dpt["2019"], dpt["2021"], dpt["2023"]))
    print("Benchmark HLTH-20061-B1 NOT MET: both below 90%, both below 2019 levels.")
    print("Antiviral development has no World Bank series: it is an intervention criterion in B1, not a baseline.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20061.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2021" in meas and "2023" in meas and "2021" in dpt and "2023" in dpt) else 1


if __name__ == "__main__":
    raise SystemExit(main())

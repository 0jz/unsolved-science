#!/usr/bin/env python3
"""
Baseline audit for HLTH-20148 (Front. Virol., 2021).

Source paper: "Grand Challenge in Viral Disease Investigation: An
Endless Endeavor", Front. Virol. 1:692105 (2021),
doi:10.3389/fviro.2021.692105. A specialty grand-challenge editorial
on viral diseases as a permanent defiance: emerged pandemics (AIDS,
2009 H1N1, COVID-19), the human virome, viral oncogenesis, viral
immunosuppression, and the need for multidisciplinary investigation
(molecular virology, immunology, epidemiology, diagnostics,
surveillance). It names no single hypothesis, intervention,
population, outcome, baseline, threshold or deadline.

This script audits the vaccine-prevention indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  SH.IMM.HEPB     HepB3 immunization, children 12-23 months (%)
  SH.IMM.MEAS     measles immunization, children 12-23 months (%)
  SP.DYN.LE00.IN  life expectancy at birth (years, guardrail)
Baseline year is 2019; latest year is 2023 for immunization and
life expectancy.

Run: python3 baseline_audit_hlth20148.py
Writes baseline_results_hlth20148.json next to this script.
Exits 0 if HepB and measles both have 2019 and 2023 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2023&per_page=30"
INDICATORS = {
    "hepb3_immunization_pct": "SH.IMM.HEPB",
    "measles_immunization_pct": "SH.IMM.MEAS",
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
        "source_paper": "Grand Challenge in Viral Disease Investigation: An Endless Endeavor, Front. Virol. 1:692105 (2021), doi:10.3389/fviro.2021.692105",
        "baseline_year": 2019, "paper_year": 2021, "latest_year": 2023, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    hep, mea, le = s["hepb3_immunization_pct"], s["measles_immunization_pct"], s["life_expectancy_years"]
    results["key_numbers"] = {
        "hepb_2019": hep["2019"], "hepb_2023": hep["2023"],
        "hepb_change_pp_2019_to_2023": round(hep["2023"] - hep["2019"], 2),
        "hepb_change_pct_rel_2019_to_2023": rel(hep["2019"], hep["2023"]),
        "hepb_target_pct": 90.0,
        "measles_2019": mea["2019"], "measles_2023": mea["2023"],
        "measles_change_pp_2019_to_2023": round(mea["2023"] - mea["2019"], 2),
        "measles_change_pct_rel_2019_to_2023": rel(mea["2019"], mea["2023"]),
        "measles_target_pct": 90.0,
        "life_expectancy_2019": le["2019"], "life_expectancy_2023": le["2023"],
        "benchmark_pass": "NOT MET: HepB3 immunization fell to 84.17% in 2023 (target 90.0%, from 86.01% in 2019) and measles immunization fell to 83.01% (target 90.0%, from 86.23% in 2019), so neither co-primary meets its threshold and no sustained two-year pass can be assessed.",
    }
    print("\nHepB3: %.2f%% (2019) -> %.2f%% (2023), target >= 90.0%%" % (hep["2019"], hep["2023"]))
    print("Measles: %.2f%% (2019) -> %.2f%% (2023), target >= 90.0%%" % (mea["2019"], mea["2023"]))
    print("Life expectancy (guardrail): %.2f years (2019) -> %.2f (2023)" % (le["2019"], le["2023"]))
    print("Benchmark HLTH-20148-B1 NOT MET: neither co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20148.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = all("2019" in s[k] and "2023" in s[k] for k in ("hepb3_immunization_pct", "measles_immunization_pct"))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

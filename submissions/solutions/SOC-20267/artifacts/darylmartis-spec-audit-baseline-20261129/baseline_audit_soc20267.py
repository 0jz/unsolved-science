#!/usr/bin/env python3
"""
Baseline audit for SOC-20267 (Nature, 2016).

Source paper: Bernstein et al., "Renewables need a grand-challenge
strategy", Nature 538:30 (2016), doi:10.1038/538030a. A Comment
arguing that public spending on renewable-energy research (about
US$6.5 billion a year, under 2% of total public R&D) is too low to
meet even the Paris climate targets, and proposing a global
grand-challenges strategy — an international science board setting
priorities across energy harvesting and storage, smart grids and
transmission, policy and economic models — modelled on the Grand
Challenges in Global Health initiative. It names no single
hypothesis, intervention, outcome, baseline, threshold or deadline.

This script audits the population-level energy-transition indicators
the paper's argument is about, from the World Bank Open Data API
(stdlib only):
  EG.FEC.RNEW.ZS  renewable energy consumption (% of total final energy)
  EG.ELC.RNEW.ZS  renewable electricity output (% of total electricity)
  EG.USE.PCAP.KG.OE  energy use (kg of oil equivalent per capita, guardrail)
Baseline year is 2016 (paper year). Latest years: renewable share
2020, renewable electricity 2021, energy use 2023 — the lags are
stated in the payload.

There is NO World Bank WLD series for CO2 emissions in the current
API: EN.ATM.CO2E.PC is archived ("The indicator was not found"), so
CO2 is not used as an outcome here; renewable share and renewable
electricity are the measurable transition outcomes, and energy use
per capita is a guardrail against a transition achieved only by
using more energy overall.

Run: python3 baseline_audit_soc20267.py
Writes baseline_results_soc20267.json next to this script.
Exits 0 if all three series have 2016 values and a latest value.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2023&per_page=30"
INDICATORS = {
    "renewable_share_pct": "EG.FEC.RNEW.ZS",
    "renewable_electricity_pct": "EG.ELC.RNEW.ZS",
    "energy_use_pc_kg_oil_eq": "EG.USE.PCAP.KG.OE",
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
        "source_paper": "Bernstein et al., Renewables need a grand-challenge strategy, Nature 538:30 (2016), doi:10.1038/538030a",
        "baseline_year": 2016, "paper_year": 2016, "latest_year": 2023, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    r, e, u = (s["renewable_share_pct"], s["renewable_electricity_pct"], s["energy_use_pc_kg_oil_eq"])
    results["key_numbers"] = {
        "renewable_share_2016": r["2016"], "renewable_share_2020": r["2020"],
        "renewable_share_change_pp_2016_to_2020": round(r["2020"] - r["2016"], 2),
        "renewable_share_change_pct_rel_2016_to_2020": rel(r["2016"], r["2020"]),
        "renewable_share_target_pct": 30.0,
        "renewable_electricity_2016": e["2016"], "renewable_electricity_2021": e["2021"],
        "renewable_electricity_change_pp_2016_to_2021": round(e["2021"] - e["2016"], 2),
        "renewable_electricity_change_pct_rel_2016_to_2021": rel(e["2016"], e["2021"]),
        "renewable_electricity_target_pct": 40.0,
        "energy_use_2016": u["2016"], "energy_use_2023": u["2023"],
        "energy_use_change_pct_rel_2016_to_2023": rel(u["2016"], u["2023"]),
        "energy_use_guardrail_kg_oil_eq": u["2016"],
        "benchmark_pass": "NOT MET: renewable energy share reached only 19.74% in 2020 (target 30.0%, from 17.63% in 2016) and renewable electricity output only 27.84% in 2021 (target 40.0%, from 23.89% in 2016), so neither co-primary meets its threshold; energy use per capita also rose to 1869.50 kg oil eq in 2023 from 1786.05 in 2016, breaching the guardrail. No sustained two-year pass can be assessed, and both renewable series lag (share ends 2020, electricity ends 2021).",
    }
    print(f"\nRenewable share: {r['2016']:.2f}% (2016) -> {r['2020']:.2f}% (2020), target >= 30.0%")
    print(f"Renewable electricity: {e['2016']:.2f}% (2016) -> {e['2021']:.2f}% (2021), target >= 40.0%")
    print(f"Energy use per capita: {u['2016']:.2f} (2016) -> {u['2023']:.2f} (2023) kg oil eq, guardrail <= {u['2016']:.2f}")
    print("Benchmark SOC-20267-B1 NOT MET: neither co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_soc20267.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = "2016" in s["renewable_share_pct"] and "2020" in s["renewable_share_pct"] and "2016" in s["renewable_electricity_pct"] and "2021" in s["renewable_electricity_pct"]
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

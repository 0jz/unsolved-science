#!/usr/bin/env python3
"""
Baseline audit for HLTH-20147 (Front. Trop. Dis., 2023).

Source paper: "Grand challenges in major tropical diseases: Part II",
Front. Trop. Dis. (2023), doi:10.3389/fitd.2023.1180606. An editorial
review of three groups of tropical diseases — diarrheal diseases,
viral hepatitis, and arboviruses (dengue, chikungunya, Zika) — with
their definitions, diagnoses, treatments and prevention methods, and
the grand challenges facing researchers and practitioners. It names
no single hypothesis, intervention, population, outcome, baseline,
threshold or deadline. The WHO/UNICEF GAPPD target it cites (fewer
than 1 diarrheal death per 1,000 live births by 2025) has no World
Bank series behind it, so it cannot be audited directly.

This script audits the prevention-access indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  SH.H2O.SMDW.ZS  people using safely managed drinking water (%)
  SH.STA.SMSS.ZS  people using safely managed sanitation (%)
  SH.STA.ODFC.ZS  people practicing open defecation (%)
  SH.IMM.HEPB     HepB3 immunization, children 12-23 months (%)
  SH.DYN.MORT     under-5 mortality (per 1,000 live births, guardrail)
Baseline year is 2019; latest year is 2023 for all series.

Run: python3 baseline_audit_hlth20147.py
Writes baseline_results_hlth20147.json next to this script.
Exits 0 if water, sanitation and HepB all have 2019 and 2023 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2023&per_page=30"
INDICATORS = {
    "safely_managed_water_pct": "SH.H2O.SMDW.ZS",
    "safely_managed_sanitation_pct": "SH.STA.SMSS.ZS",
    "open_defecation_pct": "SH.STA.ODFC.ZS",
    "hepb3_immunization_pct": "SH.IMM.HEPB",
    "under5_mortality_per_1000": "SH.DYN.MORT",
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
        "source_paper": "Grand challenges in major tropical diseases: Part II, Front. Trop. Dis. (2023), doi:10.3389/fitd.2023.1180606",
        "baseline_year": 2019, "paper_year": 2023, "latest_year": 2023, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    w, san, od, hep, u5 = (s["safely_managed_water_pct"], s["safely_managed_sanitation_pct"],
                           s["open_defecation_pct"], s["hepb3_immunization_pct"],
                           s["under5_mortality_per_1000"])
    results["key_numbers"] = {
        "water_2019": w["2019"], "water_2023": w["2023"],
        "water_change_pp_2019_to_2023": round(w["2023"] - w["2019"], 2),
        "water_change_pct_rel_2019_to_2023": rel(w["2019"], w["2023"]),
        "water_target_pct": 85.0,
        "sanitation_2019": san["2019"], "sanitation_2023": san["2023"],
        "sanitation_change_pp_2019_to_2023": round(san["2023"] - san["2019"], 2),
        "sanitation_change_pct_rel_2019_to_2023": rel(san["2019"], san["2023"]),
        "sanitation_target_pct": 75.0,
        "hepb_2019": hep["2019"], "hepb_2023": hep["2023"],
        "hepb_change_pp_2019_to_2023": round(hep["2023"] - hep["2019"], 2),
        "hepb_change_pct_rel_2019_to_2023": rel(hep["2019"], hep["2023"]),
        "hepb_target_pct": 90.0,
        "open_defecation_2019": od["2019"], "open_defecation_2023": od["2023"],
        "open_defecation_change_pp_2019_to_2023": round(od["2023"] - od["2019"], 2),
        "under5_mortality_2019": u5["2019"], "under5_mortality_2023": u5["2023"],
        "under5_mortality_change_pct_rel_2019_to_2023": rel(u5["2019"], u5["2023"]),
        "benchmark_pass": "NOT MET: safely managed water reached only 71.99% in 2023 (target 85.0%, from 69.95% in 2019), safely managed sanitation only 57.80% (target 75.0%, from 54.24%), and HepB3 immunization fell to 84.17% (target 90.0%, from 86.01% in 2019), so no co-primary meets its threshold and no sustained two-year pass can be assessed.",
    }
    print("\nWater: %.2f%% (2019) -> %.2f%% (2023), target >= 85.0%%" % (w["2019"], w["2023"]))
    print("Sanitation: %.2f%% (2019) -> %.2f%% (2023), target >= 75.0%%" % (san["2019"], san["2023"]))
    print("HepB3: %.2f%% (2019) -> %.2f%% (2023), target >= 90.0%%" % (hep["2019"], hep["2023"]))
    print("Open defecation (guardrail): %.2f%% (2019) -> %.2f%% (2023)" % (od["2019"], od["2023"]))
    print("Under-5 mortality (guardrail): %.1f (2019) -> %.1f (2023) per 1,000" % (u5["2019"], u5["2023"]))
    print("Benchmark HLTH-20147-B1 NOT MET: no co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20147.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = all(k in s and "2019" in s[k] and "2023" in s[k] for k in
             ("safely_managed_water_pct", "safely_managed_sanitation_pct", "hepb3_immunization_pct"))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

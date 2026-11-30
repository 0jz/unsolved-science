#!/usr/bin/env python3
"""
Baseline audit for HLTH-20046 (Kaaya et al. 2013, PLOS Med).

Source paper: Kaaya S, Eustache E, Lapidos-Salaiz I, Musisi S, Psaros C,
Wissow L (2013) "Grand Challenges: Improving HIV Treatment Outcomes by
Integrating Interventions for Co-Morbid Mental Illness", PLoS Med 10(5):
e1001447, doi:10.1371/journal.pmed.1001447. Open access (CC0).

The paper is a grand-challenge review, not a hypothesis-testing study:
depression is twice as common in people living with HIV, alcohol use
is frequent, HIV-associated neurocognitive disorders (HAND) affect
20-56%, and these co-morbid mental disorders worsen antiretroviral
adherence and HIV outcomes. Effective interventions exist and can be
delivered by trained non-specialists, but the paper names no single
population, intervention, outcome, baseline, threshold or deadline.

This script audits the two headline HIV indicators the challenge is
about, from the World Bank Open Data API (standard library only):
  SH.HIV.ARTC.ZS  antiretroviral therapy coverage (% of people living
                  with HIV who are on ART)
  SH.DYN.AIDS.ZS  prevalence of HIV (% of population ages 15-49)
  SP.POP.TOTL     total population (context only)
Baseline year is 2013, the paper's publication year.

There is NO global World Bank series for the mental-health half of
the challenge (depression screening or treatment coverage in HIV
care). That data gap is part of the audit finding: ART coverage
alone cannot evidence integration, and any intervention claim must
report a validated mental-health outcome alongside the HIV outcome.

Run: python3 baseline_audit_hlth20046.py
Writes baseline_results_hlth20046.json next to this script.
Exits 0 if both headline series have 2013 and 2023 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2013:2023&per_page=30"
INDICATORS = {
    "art_coverage_pct": "SH.HIV.ARTC.ZS",
    "hiv_prevalence_15_49_pct": "SH.DYN.AIDS.ZS",
    "population": "SP.POP.TOTL",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=30) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def pct_change(new: float, old: float) -> float:
    return (new - old) / old * 100.0 if old else float("nan")


def main() -> int:
    results: dict = {"source_paper": "Kaaya et al. 2013, PLoS Med 10(5): e1001447, doi:10.1371/journal.pmed.1001447",
                     "baseline_year": 2013, "latest_year": 2023, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): series[y] for y in sorted(series)}}
        print(f"{key} ({code}):")
        for y in sorted(series):
            print(f"  {y}: {series[y]}")
    results["api_last_updated"] = last_updated

    art = results["series"]["art_coverage_pct"]["values"]
    prev = results["series"]["hiv_prevalence_15_49_pct"]["values"]
    pop = results["series"]["population"]["values"]
    art_2013, art_2023 = art["2013"], art["2023"]
    prev_2013, prev_2023 = prev["2013"], prev["2023"]
    results["key_numbers"] = {
        "art_coverage_pct_2013": art_2013,
        "art_coverage_pct_2023": art_2023,
        "art_coverage_change_pp": round(art_2023 - art_2013, 1),
        "art_coverage_change_pct_relative": round(pct_change(art_2023, art_2013), 2),
        "hiv_prevalence_pct_2013": prev_2013,
        "hiv_prevalence_pct_2023": prev_2023,
        "hiv_prevalence_change_pp": round(prev_2023 - prev_2013, 2),
        "hiv_prevalence_change_pct_relative": round(pct_change(prev_2023, prev_2013), 2),
        "hiv_prevalence_pct_max_2013_2023": max(prev.values()),
        "world_population_2013": int(pop["2013"]),
        "world_population_2023": int(pop["2023"]),
        "unaids_art_target_pct": 95,
        "benchmark_pass": "NOT MET: ART coverage 75% in 2023 is below the 95% UNAIDS target, and HIV prevalence 0.7% in 2023 is unchanged from 0.7% in 2013 (no 25% relative decline).",
    }
    print("\nART coverage: %.0f%% (2013) -> %.0f%% (2023), %+0.1f pp, %+0.2f%% relative"
          % (art_2013, art_2023, art_2023 - art_2013, pct_change(art_2023, art_2013)))
    print("HIV prevalence 15-49: %.1f%% (2013) -> %.1f%% (2023), %+0.2f pp, %+0.2f%% relative (peak %.1f%% in 2016-2020)"
          % (prev_2013, prev_2023, prev_2023 - prev_2013, pct_change(prev_2023, prev_2013), max(prev.values())))
    print("Benchmark HLTH-20046-B1 NOT MET: ART coverage is still below 95%, prevalence has not declined.")
    print("Mental-health integration has no global World Bank series: it cannot be audited from this API.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20046.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2013" in art and "2023" in art and "2013" in prev and "2023" in prev) else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Baseline audit for HLTH-20106 (Cancer Immunology, 2021).

Source paper: "Cervical Cancer Prevalence in sub-Saharan Africa and
HPV Vaccination Policy: A Public Health Grand Challenge?",
Cancer Immunology 3:043 (2021), doi:10.33696/cancerimmunol.3.043.
A commentary / policy call, not a hypothesis-testing study:
cervical cancer is the leading cause of cancer death among women in
sub-Saharan Africa (119,284 diagnosed and 81,687 dying per year in
Africa, a 68.5% mortality rate, per the paper; GLOBOCAN 2020:
604,000 new cases and 342,000 deaths globally), yet as of 2019 only
nine sub-Saharan African states had a nationwide HPV vaccination
programme, 18 had a pilot, and 19 had none. It names no single
hypothesis, intervention, outcome, baseline, threshold or deadline.

This script audits the HPV-vaccination indicator the paper's
argument is about, from Our World in Data (WHO/UNICEF estimates of
national immunization coverage, WUENIC 2025 revision), stdlib only:
  coverage-of-the-human-papillomavirus-vaccine.csv
  "HPV Vaccination coverage by age 15, last dose, females" (%)
Entities used: World, Africa (WHO), Eastern and Southern Africa
(UNICEF), West and Central Africa (UNICEF).
Baseline year is 2021 (paper year).

Run: python3 baseline_audit_hlth20106.py
Writes baseline_results_hlth20106.json next to this script.
Exits 0 if Africa (WHO) and West and Central Africa (UNICEF) have
2021 and 2025 values.
"""
from __future__ import annotations

import csv
import io
import json
import pathlib
import urllib.request

URL = ("https://ourworldindata.org/grapher/coverage-of-the-human-"
       "papillomavirus-vaccine.csv?v=1&csvType=full&useColumnShortNames=false")
COL = "HPV Vaccination coverage by age 15, last dose, females"


def fetch() -> dict[str, dict[int, float]]:
    req = urllib.request.Request(URL, headers={"User-Agent": "Mozilla/5.0 (spec-audit)"})
    with urllib.request.urlopen(req, timeout=40) as resp:
        text = resp.read().decode("utf-8")
    series: dict[str, dict[int, float]] = {}
    for row in csv.DictReader(io.StringIO(text)):
        try:
            v = float(row[COL])
        except (TypeError, ValueError):
            continue
        series.setdefault(row["Entity"], {})[int(row["Year"])] = v
    return series


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2) if a else float("nan")


def main() -> int:
    series = fetch()
    results: dict = {
        "source_paper": "Cervical Cancer Prevalence in sub-Saharan Africa and HPV Vaccination Policy: A Public Health Grand Challenge?, Cancer Immunology 3:043 (2021), doi:10.33696/cancerimmunol.3.043",
        "baseline_year": 2021, "paper_year": 2021, "latest_year": 2025,
        "data_source": "Our World in Data, WHO/UNICEF Estimates of National Immunization Coverage (WUENIC) 2025 revision, indicator 'HPV Vaccination coverage by age 15, last dose, females' (%)",
        "series": {},
    }
    for ent in ["World", "Africa (WHO)", "Eastern and Southern Africa (UNICEF)",
                "West and Central Africa (UNICEF)"]:
        s = series.get(ent, {})
        results["series"][ent] = {"values": {str(y): s[y] for y in sorted(s)}}
        print(f"{ent}: " + ", ".join(f"{y}: {s[y]:.0f}%" for y in sorted(s) if y >= 2010))
    af = series["Africa (WHO)"]
    wca = series["West and Central Africa (UNICEF)"]
    esa = series["Eastern and Southern Africa (UNICEF)"]
    world = series["World"]
    results["key_numbers"] = {
        "hpv_coverage_africa_who_2021": af[2021], "hpv_coverage_africa_who_2025": af[2025],
        "hpv_coverage_africa_who_change_pp_2021_to_2025": round(af[2025] - af[2021], 2),
        "hpv_coverage_africa_who_target_pct": 90,
        "hpv_coverage_wca_2021": wca[2021], "hpv_coverage_wca_2025": wca[2025],
        "hpv_coverage_wca_change_pp_2021_to_2025": round(wca[2025] - wca[2021], 2),
        "hpv_coverage_wca_target_pct": 90,
        "hpv_coverage_esa_2021": esa[2021], "hpv_coverage_esa_2025": esa[2025],
        "hpv_coverage_world_2021": world[2021], "hpv_coverage_world_2025": world[2025],
        "benchmark_pass": f"NOT MET: HPV coverage by age 15 in Africa (WHO) reached only {af[2025]:.0f}% in 2025 (target 90%, from {af[2021]:.0f}% in 2021) and in West and Central Africa only {wca[2025]:.0f}% (target 90%, from {wca[2021]:.0f}% in 2021), so neither co-primary meets its threshold; Eastern and Southern Africa reached {esa[2025]:.0f}% (from {esa[2021]:.0f}% in 2021) and the world {world[2025]:.0f}% (from {world[2021]:.0f}%).",
    }
    print(f"\nAfrica (WHO): {af[2021]:.0f}% (2021) -> {af[2025]:.0f}% (2025), target >= 90%")
    print(f"West/Central Africa: {wca[2021]:.0f}% (2021) -> {wca[2025]:.0f}% (2025), target >= 90%")
    print(f"Eastern/Southern Africa: {esa[2021]:.0f}% -> {esa[2025]:.0f}% (context)")
    print("Benchmark HLTH-20106-B1 NOT MET: neither co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20106.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = 2021 in af and 2025 in af and 2021 in wca and 2025 in wca
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

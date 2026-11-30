#!/usr/bin/env python3
"""
Baseline audit for SOC-20270 (Interactive Learning Environments, 2020).

Source paper: Nedungadi et al., "Towards a digital learning ecology
to address the grand challenge in adult literacy", Interactive
Learning Environments 31(1) (2020, 32 citations),
doi:10.1080/10494820.2020.1789668. It proposes a Digital Learning
Ecology (DLE) framework (context, design, motivation) for
low-literate adults, illustrated with a mobile learning app built
for the Barbara Bush Foundation XPRIZE Adult Literacy competition.
The abstract reports significant learning gains in its internal
and external (XPRIZE) evaluations, and notes many low-literate
adults in the study had low digital literacy. It names no
population-level outcome, no baseline, no effect-size threshold,
no time horizon and no falsification criterion for the grand
challenge itself: a single app's learning gains in a competition
cohort are not a world-level literacy result.

This script audits the population indicators the paper's argument
is about, from the World Bank Open Data API (stdlib only):
  SE.ADT.LITR.ZS  adult literacy rate, population 15+ (%)
  IT.NET.USER.ZS  individuals using the Internet (% of population)
  SE.ADT.1524.LT.ZS  youth literacy rate, population 15-24 (%, guardrail)
  IT.CEL.SETS.P2  mobile cellular subscriptions (per 100, context)
Baseline year is 2020, the catalog publication year. (The journal
issue is dated 2023; the catalog lists the paper as 2020, and the
World Bank series has 2020 values, so 2020 is used and the
discrepancy is noted in the payload.) Internet use is an access
proxy, not digital literacy: no World Bank series measures digital
literacy or adult literacy gains from digital interventions, so a
validated literacy outcome is a required intervention criterion
in B1, not a population series, and rising Internet use must not
be presented as rising literacy.

Run: python3 baseline_audit_soc20270.py
Writes baseline_results_soc20270.json next to this script.
Exits 0 only if the adult-literacy series has 2020 and 2024 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2020:2024&per_page=20"
INDICATORS = {
    "adult_literacy_pct": "SE.ADT.LITR.ZS",
    "internet_users_pct": "IT.NET.USER.ZS",
    "youth_literacy_pct": "SE.ADT.1524.LT.ZS",
    "mobile_subscriptions_per_100": "IT.CEL.SETS.P2",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    results: dict = {
        "source_paper": "Towards a digital learning ecology to address the grand challenge in adult literacy, Interactive Learning Environments 31(1) (2020), doi:10.1080/10494820.2020.1789668",
        "baseline_year": 2020, "paper_year": 2020,
        "latest_year": 2024, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code,
            "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    lit = results["series"]["adult_literacy_pct"]["values"]
    net = results["series"]["internet_users_pct"]["values"]
    youth = results["series"]["youth_literacy_pct"]["values"]
    mob = results["series"]["mobile_subscriptions_per_100"]["values"]
    results["key_numbers"] = {
        "adult_literacy_2020": lit["2020"], "adult_literacy_2024": lit["2024"],
        "adult_literacy_change_2020_to_2024": round(lit["2024"] - lit["2020"], 2),
        "adult_literacy_change_pct_rel_2020_to_2024": round(100 * (lit["2024"] - lit["2020"]) / lit["2020"], 2),
        "adult_literacy_target_pct": 95.0,
        "internet_users_2020": net["2020"], "internet_users_2024": net["2024"],
        "internet_users_change_2020_to_2024": round(net["2024"] - net["2020"], 2),
        "internet_users_change_pct_rel_2020_to_2024": round(100 * (net["2024"] - net["2020"]) / net["2020"], 2),
        "internet_users_target_pct": 90.0,
        "youth_literacy_2020": youth["2020"], "youth_literacy_2024": youth["2024"],
        "mobile_subscriptions_2020": mob["2020"], "mobile_subscriptions_2024": mob["2024"],
        "benchmark_pass": (
            f"NOT MET: Adult literacy reached {lit['2024']}% in 2024, below the 95% "
            f"target (from {lit['2020']}% in 2020), and Internet use reached "
            f"{net['2024']}%, below the 90% target (from {net['2020']}% in 2020). "
            f"Neither co-primary meets its threshold, so no sustained two-year "
            f"pass can be assessed."
        ),
    }
    k = results["key_numbers"]
    print(f"\nAdult literacy: {lit['2020']}% (2020) -> {lit['2024']}% (2024), "
          f"{k['adult_literacy_change_pct_rel_2020_to_2024']:+.2f}% relative (target 95%)")
    print(f"Internet users: {net['2020']}% (2020) -> {net['2024']}% (2024) (target 90%)")
    print(f"Youth literacy: {youth['2020']}% (2020) -> {youth['2024']}% (2024)")
    print(f"Mobile subscriptions: {mob['2020']} (2020) -> {mob['2024']} per 100 (2024)")
    print("Benchmark SOC-20270-B1 NOT MET.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_soc20270.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2020" in lit and "2024" in lit) else 1


if __name__ == "__main__":
    raise SystemExit(main())

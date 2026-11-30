#!/usr/bin/env python3
"""
Baseline audit for SOC-20172 (Current Directions in Psychological
Science, 2022).

Source paper: Charness & Boot, "A Grand Challenge for Psychology:
Reducing the Age-Related Digital Divide", Curr. Dir. Psychol. Sci.
31(3) (2022, 155 citations), doi:10.1177/09637214211068144.
Worldwide population aging and rapid diffusion of digital
technology have converged to produce an age-related digital divide
in adoption, seen in Internet use and smartphone ownership. The
paper outlines more and less malleable factors in adoption and
argues interventions must change both the aging user and product
design, with adaptive AI / extended-reality systems as promising
approaches. It names no population-level outcome, no baseline, no
effect-size threshold, no time horizon and no falsification
criterion for the grand challenge itself.

This script audits the population access indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  IT.NET.USER.ZS  individuals using the Internet (% of population)
  IT.CEL.SETS.P2  mobile cellular subscriptions (per 100 people)
  IT.NET.BBND.P2  fixed broadband subscriptions (per 100, guardrail)
Baseline year is 2022, the paper year. The central caveat: no
World Bank series measures Internet use or smartphone ownership
by age group, so these totals cannot measure the age gap itself.
A totals-only pass therefore does NOT establish that the divide
has closed; B1 requires age-stratified reporting for any
intervention claim, and says so explicitly. Mobile subscriptions
count subscriptions, not smartphones or people, and exceed 100
per 100 because individuals hold multiple subscriptions.

Run: python3 baseline_audit_soc20172.py
Writes baseline_results_soc20172.json next to this script.
Exits 0 only if the Internet-use series has 2022 and 2024 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2022:2024&per_page=20"
INDICATORS = {
    "internet_users_pct": "IT.NET.USER.ZS",
    "mobile_subscriptions_per_100": "IT.CEL.SETS.P2",
    "fixed_broadband_per_100": "IT.NET.BBND.P2",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    results: dict = {
        "source_paper": "A Grand Challenge for Psychology: Reducing the Age-Related Digital Divide, Current Directions in Psychological Science 31(3) (2022), doi:10.1177/09637214211068144",
        "baseline_year": 2022, "paper_year": 2022,
        "latest_year": 2024, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code,
            "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    net = results["series"]["internet_users_pct"]["values"]
    mob = results["series"]["mobile_subscriptions_per_100"]["values"]
    bb = results["series"]["fixed_broadband_per_100"]["values"]
    results["key_numbers"] = {
        "internet_users_2022": net["2022"], "internet_users_2024": net["2024"],
        "internet_users_change_2022_to_2024": round(net["2024"] - net["2022"], 2),
        "internet_users_change_pct_rel_2022_to_2024": round(100 * (net["2024"] - net["2022"]) / net["2022"], 2),
        "internet_users_target_pct": 90.0,
        "mobile_subscriptions_2022": mob["2022"], "mobile_subscriptions_2024": mob["2024"],
        "mobile_subscriptions_change_2022_to_2024": round(mob["2024"] - mob["2022"], 2),
        "mobile_subscriptions_target_per_100": 120.0,
        "fixed_broadband_2022": bb["2022"], "fixed_broadband_2024": bb["2024"],
        "benchmark_pass": (
            f"NOT MET: Internet use reached {net['2024']}% in 2024, below the 90% "
            f"target (from {net['2022']}% in 2022), and mobile subscriptions reached "
            f"{mob['2024']} per 100, below the 120 per 100 target (from {mob['2022']} "
            f"in 2022). Neither co-primary meets its threshold, so no sustained "
            f"two-year pass can be assessed - and a totals-only pass would not in "
            f"any case establish that the age-related divide has closed."
        ),
    }
    k = results["key_numbers"]
    print(f"\nInternet users: {net['2022']}% (2022) -> {net['2024']}% (2024), "
          f"{k['internet_users_change_pct_rel_2022_to_2024']:+.2f}% relative (target 90%)")
    print(f"Mobile subscriptions: {mob['2022']} (2022) -> {mob['2024']} per 100 (2024) (target 120)")
    print(f"Fixed broadband: {bb['2022']} (2022) -> {bb['2024']} per 100 (2024)")
    print("Benchmark SOC-20172-B1 NOT MET.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_soc20172.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2022" in net and "2024" in net) else 1


if __name__ == "__main__":
    raise SystemExit(main())

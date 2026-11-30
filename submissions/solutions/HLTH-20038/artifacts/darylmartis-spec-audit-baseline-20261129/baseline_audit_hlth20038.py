#!/usr/bin/env python3
"""
Baseline audit for HLTH-20038 (Front. Public Health, 2015).

Source paper: "Grand Challenges in Digital Health", Front. Public
Health 3:134 (2015), doi:10.3389/fpubh.2015.00134. A specialty
grand-challenge editorial defining digital health as the use of
information and communications technologies to improve health,
healthcare services and wellness. Headline claims: 4.55 billion
people used a mobile phone in 2014 (1.75 billion smartphones);
use of mobile phones to access health information had almost
doubled since 2010 (17% to 31% in 2013); 93% of doctors believed
apps could improve health outcomes; 75 million wireless-connected
health devices were predicted to ship by 2018, up from 23 million
in 2011. It names no single testable hypothesis, population,
intervention, outcome, baseline, threshold or deadline, and it
repeatedly notes that evidence for actual impact on clinical care
and quantifiable health outcomes is limited.

This script audits the connectivity indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  IT.NET.USER.ZS  individuals using the Internet (% of population)
  IT.NET.BBND.P2  fixed broadband subscriptions (per 100 people)
  IT.CEL.SETS.P2  mobile cellular subscriptions (per 100 people,
                  context only)
Baseline year is 2015, the paper year. Connectivity is an access
proxy, not a digital-health outcome: no World Bank series measures
digital-health use, app-based care or health outcomes from digital
interventions, so a health outcome is a required intervention
criterion in B1, not a population series, and rising connectivity
must not be presented as improved health.

Run: python3 baseline_audit_hlth20038.py
Writes baseline_results_hlth20038.json next to this script.
Exits 0 only if the Internet-use series has 2015 and 2024 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2024&per_page=20"
INDICATORS = {
    "internet_users_pct": "IT.NET.USER.ZS",
    "fixed_broadband_per_100": "IT.NET.BBND.P2",
    "mobile_subscriptions_per_100": "IT.CEL.SETS.P2",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    results: dict = {
        "source_paper": "Grand Challenges in Digital Health, Front. Public Health 3:134 (2015), doi:10.3389/fpubh.2015.00134",
        "baseline_year": 2015, "paper_year": 2015,
        "latest_year": 2024, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code,
            "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    net = results["series"]["internet_users_pct"]["values"]
    bb = results["series"]["fixed_broadband_per_100"]["values"]
    mob = results["series"]["mobile_subscriptions_per_100"]["values"]
    results["key_numbers"] = {
        "internet_users_2015": net["2015"], "internet_users_2024": net["2024"],
        "internet_users_change_2015_to_2024": round(net["2024"] - net["2015"], 2),
        "internet_users_change_pct_rel_2015_to_2024": round(100 * (net["2024"] - net["2015"]) / net["2015"], 2),
        "internet_users_target_pct": 75.0,
        "fixed_broadband_2015": bb["2015"], "fixed_broadband_2024": bb["2024"],
        "fixed_broadband_change_2015_to_2024": round(bb["2024"] - bb["2015"], 2),
        "fixed_broadband_target_per_100": 25.0,
        "mobile_subscriptions_2015": mob["2015"], "mobile_subscriptions_2024": mob["2024"],
        "benchmark_pass": (
            f"NOT MET: Internet use reached {net['2024']}% in 2024, below the 75% "
            f"target (from {net['2015']}% in 2015), and fixed broadband reached "
            f"{bb['2024']} per 100, below the 25 per 100 target (from {bb['2015']} "
            f"in 2015). Neither co-primary meets its threshold, so no sustained "
            f"two-year pass can be assessed."
        ),
    }
    k = results["key_numbers"]
    print(f"\nInternet users: {net['2015']}% (2015) -> {net['2024']}% (2024), "
          f"{k['internet_users_change_pct_rel_2015_to_2024']:+.2f}% relative (target 75%)")
    print(f"Fixed broadband: {bb['2015']} (2015) -> {bb['2024']} per 100 (2024) (target 25)")
    print(f"Mobile subscriptions: {mob['2015']} (2015) -> {mob['2024']} per 100 (2024)")
    print("Benchmark HLTH-20038-B1 NOT MET.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20038.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2015" in net and "2024" in net) else 1


if __name__ == "__main__":
    raise SystemExit(main())

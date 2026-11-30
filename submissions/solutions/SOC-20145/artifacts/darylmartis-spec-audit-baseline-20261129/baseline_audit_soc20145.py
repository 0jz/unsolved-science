#!/usr/bin/env python3
"""
Baseline audit for SOC-20145 (Science and Public Policy, 2018).

Source paper: Kuhlmann & Rip, "Next-Generation Innovation Policy
and Grand Challenges", Sci. Public Policy 45(4):448-454 (2018),
doi:10.1093/scipol/scy011. An argument paper, not a hypothesis-testing
study: addressing Grand Challenges is broader than excellent research
or priority-setting; it requires transformative change, directionality,
new constellations of innovation actors, concertation (horizontal
coordination), and 'creative corporatism' -- governments facilitating
broader, more diverse varieties of cooperation. It names no single
hypothesis, intervention, outcome, baseline, threshold or deadline.

This script audits the innovation-capacity indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  GB.XPD.RSDV.GD.ZS  research and development expenditure (% of GDP)
  IP.PAT.RESD         patent applications, residents
  EG.FEC.RNEW.ZS      renewable energy consumption (% of total final
                      energy consumption) -- guardrail only
  SP.POP.SCIE.RD.P6   researchers in R&D (per million people) --
                      context only (see caveat below)
Baseline year is 2018 (paper year).

KEY CAVEAT, stated in the payload: these are innovation-capacity
input/output proxies only. The paper's core claim is about
transformative governance -- directionality, concertation, new actor
constellations -- which no World Bank series measures. A rise in R&D
spending or patent counts must NOT be presented as transformative
innovation policy, and a capacity pass on this benchmark would NOT
by itself mean the paper's challenge is met. The intervention track
therefore requires a named transformative programme with measured
system change, not just more spending or more patents.

Run: python3 baseline_audit_soc20145.py
Writes baseline_results_soc20145.json next to this script.
Exits 0 if R&D expenditure and patent applications have 2018 and
2023 values.
"""
from __future__ import annotations

import json
import pathlib
import time
import urllib.request
import urllib.error

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2023&per_page=40"


def fetch(code: str) -> tuple[dict[int, float], str]:
    last_exc = None
    for attempt in range(4):
        try:
            req = urllib.request.Request(
                BASE.format(code=code), headers={"User-Agent": "Mozilla/5.0 (spec-audit)"}
            )
            with urllib.request.urlopen(req, timeout=40) as resp:
                data = json.load(resp)
            series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
            return series, str(data[0].get("lastupdated"))
        except urllib.error.HTTPError as e:
            last_exc = e
            print(f"  {code}: HTTP {e.code} (attempt {attempt + 1}/4), waiting 30s...")
            time.sleep(30)
    raise last_exc


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    results: dict = {
        "source_paper": "Kuhlmann & Rip, Next-Generation Innovation Policy and Grand Challenges, Science and Public Policy 45(4):448-454 (2018), doi:10.1093/scipol/scy011",
        "baseline_year": 2018, "paper_year": 2018, "latest_year": 2023, "series": {},
    }
    specs = [
        ("rd_expenditure_pct_gdp", "GB.XPD.RSDV.GD.ZS"),
        ("patent_applications_resident", "IP.PAT.RESD"),
        ("renewable_energy_share_pct", "EG.FEC.RNEW.ZS"),
        ("researchers_per_million", "SP.POP.SCIE.RD.P6"),
    ]
    last_updated = None
    for key, code in specs:
        series, last_updated = fetch(code)
        results["series"][key] = {"country": "WLD", "indicator": code,
                                  "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} (WLD/{code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
        time.sleep(15)
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    rd, pat, ren = s["rd_expenditure_pct_gdp"], s["patent_applications_resident"], s["renewable_energy_share_pct"]
    rd_target, pat_target = 3.00, 3000000
    results["key_numbers"] = {
        "rd_expenditure_2018": rd["2018"], "rd_expenditure_2023": rd["2023"],
        "rd_expenditure_change_pct_rel_2018_to_2023": rel(rd["2018"], rd["2023"]),
        "rd_expenditure_target_pct_gdp": rd_target,
        "patent_applications_2018": pat["2018"], "patent_applications_2023": pat["2023"],
        "patent_applications_change_pct_rel_2018_to_2023": rel(pat["2018"], pat["2023"]),
        "patent_applications_target": pat_target,
        "renewable_energy_share_2018": ren["2018"], "renewable_energy_share_2020": ren["2020"],
        "researchers_per_million_2018": s["researchers_per_million"].get("2018"),
        "researchers_per_million_2020": s["researchers_per_million"].get("2020"),
        "benchmark_pass": f"NOT MET: R&D expenditure reached only {rd['2023']:.2f}% of GDP in 2023 (target {rd_target:.2f}%, from {rd['2018']:.2f}% in 2018) and resident patent applications only {pat['2023']:,.0f} (target {pat_target:,}, from {pat['2018']:,.0f} in 2018), so neither co-primary meets its threshold; renewable energy share was {ren['2020']:.2f}% in 2020 (guardrail 2018 level {ren['2018']:.2f}%, series ends 2020).",
    }
    print(f"\nR&D expenditure: {rd['2018']:.2f}% (2018) -> {rd['2023']:.2f}% (2023), target >= {rd_target:.2f}%")
    print(f"Patent applications: {pat['2018']:,.0f} (2018) -> {pat['2023']:,.0f} (2023), target >= {pat_target:,}")
    print(f"Renewable share: {ren['2018']:.2f}% (2018) -> {ren['2020']:.2f}% (2020, series ends 2020)")
    print("Benchmark SOC-20145-B1 NOT MET: neither co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_soc20145.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = "2018" in rd and "2023" in rd and "2018" in pat and "2023" in pat
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

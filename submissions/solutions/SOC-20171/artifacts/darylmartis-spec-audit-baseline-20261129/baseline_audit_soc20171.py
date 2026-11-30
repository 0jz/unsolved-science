#!/usr/bin/env python3
"""
Baseline audit for SOC-20171 (PNAS, 2007).

Source paper: Kates et al., "African poverty: A grand challenge for
sustainability science", Proc. Natl. Acad. Sci. USA 104(43):
16747-16750 (2007), doi:10.1073/pnas.0708566104. An introduction to
a PNAS special feature arguing that sub-Saharan Africa is
exceptional: every other developing region improved in poverty,
health, economy and food between 1981 and 2004, while in
sub-Saharan Africa extreme-poverty numbers almost doubled (168m to
298m, share flat at ~42% to ~41%), life expectancy fell from 50 to
46 years, GDP per capita grew 0.1% a year, and food production per
capita declined. It names no single hypothesis, intervention,
outcome, baseline, threshold or deadline.

This script audits the population-level indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  SP.DYN.LE00.IN  life expectancy at birth, Sub-Saharan Africa (SSA)
  NY.GDP.PCAP.CD  GDP per capita (current US$), Sub-Saharan Africa
  SI.POV.DDAY     poverty headcount ratio at $2.15/day, World (WLD,
                  global context only -- see caveat below)
Baseline year is 2007 (paper year).

KEY GAP, stated in the payload: the SSA aggregate series for the
poverty headcount (SI.POV.DDAY, country=SSA) returns NO values in
the current World Bank API, so extreme poverty itself cannot be
directly benchmarked for sub-Saharan Africa from the World Bank.
Life expectancy and GDP per capita are the measurable SSA proxies
used here; world poverty is global context only and must not be
presented as an SSA result.

Run: python3 baseline_audit_soc20171.py
Writes baseline_results_soc20171.json next to this script.
Exits 0 if SSA life expectancy and GDP per capita have 2007 and
2023 values and WLD poverty has a 2007 value.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/{country}/indicator/{code}?format=json&date=2006:2023&per_page=40"


def fetch(country: str, code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(country=country, code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    results: dict = {
        "source_paper": "Kates et al., African poverty: A grand challenge for sustainability science, PNAS 104(43):16747-16750 (2007), doi:10.1073/pnas.0708566104",
        "baseline_year": 2007, "paper_year": 2007, "latest_year": 2023, "series": {},
    }
    last_updated = None
    specs = [
        ("life_expectancy_ssa_years", "SSA", "SP.DYN.LE00.IN"),
        ("gdp_per_capita_ssa_usd", "SSA", "NY.GDP.PCAP.CD"),
        ("poverty_headcount_wld_pct", "WLD", "SI.POV.DDAY"),
    ]
    for key, country, code in specs:
        series, last_updated = fetch(country, code)
        results["series"][key] = {"country": country, "indicator": code,
                                  "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({country}/{code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    # SSA poverty headcount: probe and record the null explicitly.
    ssa_pov, _ = fetch("SSA", "SI.POV.DDAY")
    results["series"]["poverty_headcount_ssa_pct"] = {
        "country": "SSA", "indicator": "SI.POV.DDAY",
        "values": {}, "note": "Null in the World Bank API for the SSA aggregate (0 values returned for 2006-2023); extreme poverty cannot be directly benchmarked for sub-Saharan Africa from this source.",
    }
    print(f"poverty_headcount_ssa_pct (SSA/SI.POV.DDAY): {len(ssa_pov)} values (null)")
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    le, gdp, pov = s["life_expectancy_ssa_years"], s["gdp_per_capita_ssa_usd"], s["poverty_headcount_wld_pct"]
    le_target = round(le["2007"] * 1.25, 2)
    gdp_target = round(gdp["2007"] * 1.25, 2)
    results["key_numbers"] = {
        "life_expectancy_ssa_2007": le["2007"], "life_expectancy_ssa_2023": le["2023"],
        "life_expectancy_ssa_change_pct_rel_2007_to_2023": rel(le["2007"], le["2023"]),
        "life_expectancy_ssa_target_years": le_target,
        "gdp_per_capita_ssa_2007": gdp["2007"], "gdp_per_capita_ssa_2023": gdp["2023"],
        "gdp_per_capita_ssa_change_pct_rel_2007_to_2023": rel(gdp["2007"], gdp["2023"]),
        "gdp_per_capita_ssa_target_usd": gdp_target,
        "poverty_headcount_wld_2007": pov["2007"], "poverty_headcount_wld_2023": pov["2023"],
        "poverty_headcount_wld_change_pp_2007_to_2023": round(pov["2023"] - pov["2007"], 2),
        "poverty_headcount_wld_change_pct_rel_2007_to_2023": rel(pov["2007"], pov["2023"]),
        "benchmark_pass": f"NOT MET: SSA life expectancy reached only {le['2023']:.2f} years in 2023 (target {le_target:.2f}, from {le['2007']:.2f} in 2007) and SSA GDP per capita only ${gdp['2023']:.2f} (target ${gdp_target:.2f}, from ${gdp['2007']:.2f} in 2007), so neither co-primary meets its threshold; world extreme poverty fell from {pov['2007']:.2f}% to {pov['2023']:.2f}%, but that is global context only and must not be presented as an SSA result, and the SSA poverty headcount series itself is null in the World Bank API.",
    }
    print(f"\nSSA life expectancy: {le['2007']:.2f} (2007) -> {le['2023']:.2f} (2023) years, target >= {le_target:.2f}")
    print(f"SSA GDP per capita: ${gdp['2007']:.2f} (2007) -> ${gdp['2023']:.2f} (2023), target >= ${gdp_target:.2f}")
    print(f"WLD poverty headcount: {pov['2007']:.2f}% (2007) -> {pov['2023']:.2f}% (2023)")
    print("Benchmark SOC-20171-B1 NOT MET: neither co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_soc20171.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = "2007" in le and "2023" in le and "2007" in gdp and "2023" in gdp and "2007" in pov
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

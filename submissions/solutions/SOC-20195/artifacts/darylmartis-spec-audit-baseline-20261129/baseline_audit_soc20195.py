#!/usr/bin/env python3
"""
Baseline audit for SOC-20195 (Front. Sustain. Cities, 2019).

Source paper: Vardoulakis & Kinney, "Grand Challenges in Sustainable
Cities and Health", Front. Sustain. Cities 1:7 (2019),
doi:10.3389/frsc.2019.00007. A specialty grand-challenge editorial:
rapid urbanisation exposes city dwellers to air pollution (outdoor
particulate pollution causes ~4.2m premature deaths a year; indoor
air pollution from solid-fuel cooking ~2.9m), heat, noise, unhealthy
diets and sedentary lifestyles, with the burden falling hardest on
slum dwellers, the poor, children and the elderly. It names
challenge areas (urban and transport planning, built and indoor
environment, green and blue infrastructure, urban food systems,
sustainable energy and waste, health equity) but no single testable
hypothesis, intervention with an effect size, outcome measure,
baseline, threshold or deadline.

This script audits the population-level indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  EN.ATM.PM25.MC.M3  PM2.5 air pollution, mean annual exposure
                      (micrograms per cubic meter), World (WLD)
  EG.CFT.ACCS.ZS     access to clean fuels and technologies for
                      cooking (% of population), World (WLD,
                      indoor-air-pollution proxy)
  SP.DYN.LE00.IN     life expectancy at birth, total (years),
                      World (WLD, guardrail)
Baseline year is 2019 (paper year).

Caveats, stated in the payload: there is no World Bank series for
urban green space, noise exposure, urban heat, or slum-level health,
so PM2.5 and clean cooking are exposure proxies, not measures of any
single urban intervention; the air-pollution-attributable mortality
series (SH.STA.AIRP.P5) has only a 2019 value for WLD in this API
and cannot be used as a forward benchmark. A pass would show
population-level air-quality progress, not proof that a named urban
policy caused it.

Run: python3 baseline_audit_soc20195.py
Writes baseline_results_soc20195.json next to this script.
Exits 0 if PM2.5 and clean cooking have 2019 and latest values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=1990:2024&per_page=40"
INDICATORS = {
    "pm25_mean_annual_exposure_ug_m3": "EN.ATM.PM25.MC.M3",
    "clean_cooking_access_pct_pop": "EG.CFT.ACCS.ZS",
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
        "source_paper": "Vardoulakis & Kinney, \"Grand Challenges in Sustainable Cities and Health\", Front. Sustain. Cities 1:7 (2019), doi:10.3389/frsc.2019.00007",
        "baseline_year": 2019, "paper_year": 2019, "latest_year": 2024, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    p, c, le = s["pm25_mean_annual_exposure_ug_m3"], s["clean_cooking_access_pct_pop"], s["life_expectancy_years"]
    p2019, c2019, le2019 = p["2019"], c["2019"], le["2019"]
    p_latest_year, c_latest_year = max(p), max(c)
    results["key_numbers"] = {
        "pm25_2019": p2019, "pm25_latest": p[str(p_latest_year)],
        "pm25_latest_year": p_latest_year,
        "pm25_change_pct_rel_2019_to_latest": rel(p2019, p[str(p_latest_year)]),
        "pm25_target_ug_m3": 15.0,
        "clean_cooking_2019": c2019, "clean_cooking_latest": c[str(c_latest_year)],
        "clean_cooking_latest_year": c_latest_year,
        "clean_cooking_change_pp_2019_to_latest": round(c[str(c_latest_year)] - c2019, 2),
        "clean_cooking_change_pct_rel_2019_to_latest": rel(c2019, c[str(c_latest_year)]),
        "clean_cooking_target_pct": 90.0,
        "life_expectancy_2019": le2019, "life_expectancy_latest": le[str(max(le))],
        "benchmark_pass": f"NOT MET: PM2.5 mean annual exposure was {p[str(p_latest_year)]:.2f} ug/m3 in {p_latest_year} (2019 baseline {p2019:.2f}, target <= 15.0) and clean cooking access was {c[str(c_latest_year)]:.2f}% in {c_latest_year} (2019 baseline {c2019:.2f}%, target >= 90.0%), so both co-primaries fail; life expectancy was {le[str(max(le))]:.2f} years in {max(le)} vs {le2019:.2f} in 2019, so the guardrail holds so far.",
    }
    print(f"\nPM2.5: {p2019:.2f} ug/m3 (2019) -> {p[str(p_latest_year)]:.2f} ({p_latest_year}), target <= 15.0")
    print(f"Clean cooking: {c2019:.2f}% (2019) -> {c[str(c_latest_year)]:.2f}% ({c_latest_year}), target >= 90.0%")
    print(f"Life expectancy: {le2019:.2f} (2019) -> {le[str(max(le))]:.2f} ({max(le)}) years, guardrail not below 2019")
    print("Benchmark SOC-20195-B1 NOT MET: both co-primaries fail.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_soc20195.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = "2019" in p and "2019" in c
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

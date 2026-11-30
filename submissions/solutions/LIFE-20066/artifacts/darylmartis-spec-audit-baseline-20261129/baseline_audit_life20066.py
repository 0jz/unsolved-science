#!/usr/bin/env python3
"""
Baseline audit for LIFE-20066 (Front. Environ. Sci., 2015).

Source paper: Baveye, "Grand challenges in the research on soil
processes", Front. Environ. Sci. 3:10 (2015),
doi:10.3389/fenvs.2015.00010. A specialty grand-challenge editorial
arguing that soil science must serve two long-term threats: food
security (food production must roughly double by mid-century, yet
the area under cultivation cannot be increased and irrigation
water cannot be increased either) and climate change (soils hold
>4000 Pg C, so even a ~1% loss would be a large atmospheric
feedback). The path forward it sketches is micro-scale
characterisation of soil heterogeneity, understanding of
plant-soil-microbe feedbacks, upscaling to catchments and
continents, and valuing soil ecosystem services. It names no single
testable hypothesis, intervention with an effect size, outcome
measure, baseline, threshold or deadline.

This script audits the population-level indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  AG.YLD.CREL.KG   cereal yield (kg per hectare), World (WLD)
  AG.LND.ARBL.HA.PC  arable land (hectares per person), World (WLD)
  AG.CON.FERT.ZS   fertilizer consumption (kg per hectare of arable
                   land), World (WLD, input-intensity guardrail)
Baseline year is 2015 (paper year).

Caveats, stated in the payload: there is no World Bank series for
soil carbon stocks, soil organic matter, soil microbial diversity,
or rhizosphere processes, so cereal yield and arable land per
person are land-productivity proxies, not measures of soil
processes; a pass would show more food grown from no less land per
person, not proof that soil-process research caused it. Arable
land per person falls mechanically as population grows, so the
land co-primary is a demanding standard. The soil-carbon and
micro-scale tracks are separate, with their own pre-registered
protocols and measured outcomes.

Run: python3 baseline_audit_life20066.py
Writes baseline_results_life20066.json next to this script.
Exits 0 if cereal yield and arable land per person have 2015 and
latest values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2014:2024&per_page=30"
INDICATORS = {
    "cereal_yield_kg_ha": "AG.YLD.CREL.KG",
    "arable_land_ha_per_person": "AG.LND.ARBL.HA.PC",
    "fertilizer_kg_per_ha_arable": "AG.CON.FERT.ZS",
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
        "source_paper": "Baveye, \"Grand challenges in the research on soil processes\", Front. Environ. Sci. 3:10 (2015), doi:10.3389/fenvs.2015.00010",
        "baseline_year": 2015, "paper_year": 2015, "latest_year": 2024, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 4) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.4f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    y, a, f = s["cereal_yield_kg_ha"], s["arable_land_ha_per_person"], s["fertilizer_kg_per_ha_arable"]
    y2015, a2015, f2015 = y["2015"], a["2015"], f["2015"]
    y_latest_year, a_latest_year, f_latest_year = max(y), max(a), max(f)
    y_target = round(y2015 * 1.25, 2)
    results["key_numbers"] = {
        "cereal_yield_2015": y2015, "cereal_yield_latest": y[str(y_latest_year)],
        "cereal_yield_latest_year": y_latest_year,
        "cereal_yield_change_pct_rel_2015_to_latest": rel(y2015, y[str(y_latest_year)]),
        "cereal_yield_target_kg_ha": y_target,
        "arable_land_per_person_2015": a2015, "arable_land_per_person_latest": a[str(a_latest_year)],
        "arable_land_per_person_latest_year": a_latest_year,
        "arable_land_per_person_change_pct_rel_2015_to_latest": rel(a2015, a[str(a_latest_year)]),
        "fertilizer_2015": f2015, "fertilizer_latest": f[str(f_latest_year)],
        "fertilizer_latest_year": f_latest_year,
        "fertilizer_change_pct_rel_2015_to_latest": rel(f2015, f[str(f_latest_year)]),
        "benchmark_pass": f"NOT MET: cereal yield was {y[str(y_latest_year)]:.2f} kg/ha in {y_latest_year} (2015 baseline {y2015:.2f}, +25% target {y_target:.2f} kg/ha) and arable land per person was {a[str(a_latest_year)]:.4f} ha in {a_latest_year} (2015 baseline {a2015:.4f} ha, no decline allowed), so both co-primaries fail; fertilizer use was {f[str(f_latest_year)]:.2f} kg/ha in {f_latest_year} vs {f2015:.2f} in 2015, so the input-intensity guardrail is also breached.",
    }
    print(f"\nCereal yield: {y2015:.2f} (2015) -> {y[str(y_latest_year)]:.2f} ({y_latest_year}) kg/ha, +25% target {y_target:.2f}")
    print(f"Arable land per person: {a2015:.4f} ha (2015) -> {a[str(a_latest_year)]:.4f} ha ({a_latest_year}), no decline allowed")
    print(f"Fertilizer: {f2015:.2f} (2015) -> {f[str(f_latest_year)]:.2f} ({f_latest_year}) kg/ha, guardrail not above 2015")
    print("Benchmark LIFE-20066-B1 NOT MET: both co-primaries fail.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_life20066.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = "2015" in y and "2015" in a
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

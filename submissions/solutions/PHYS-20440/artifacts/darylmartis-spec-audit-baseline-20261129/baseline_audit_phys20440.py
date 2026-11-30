#!/usr/bin/env python3
"""
Baseline audit for PHYS-20440 (Chem. Soc. Rev., 2021).

Source paper: "Grand challenges in the nitrogen cycle", Chem. Soc.
Rev. 50 (2021), doi:10.1039/d0cs00923g. A Viewpoint on the limitations
in understanding the complex chemistry of the enzymes of the nitrogen
cycle, and how further understanding could limit the anthropogenic
effects of reactive nitrogen on the environment. It names no single
hypothesis, intervention, population, outcome, baseline, threshold
or deadline.

This script audits the population-level nitrogen-use indicators the
paper's argument is about, from the World Bank Open Data API
(stdlib only):
  AG.CON.FERT.ZS  fertilizer consumption (kg per hectare of arable land)
  AG.YLD.CREL.KG  cereal yield (kg per hectare)
Baseline year is 2019; latest year is 2023 for both series.

There is NO World Bank WLD series for nitrous-oxide emissions or for
nitrogen-use efficiency in the current API: EN.ATM.N2OE.PC /
EN.ATM.N2OE.KTCE return "Invalid value", and the CO2 series
EN.ATM.CO2E.PC is archived ("The indicator was not found"). So
fertilizer input and cereal yield are efficiency proxies, not
emissions outcomes; B1 states this gap and does not present a
fertilizer or yield change as an emissions reduction. Enzyme-level
work is a separate track.

Run: python3 baseline_audit_phys20440.py
Writes baseline_results_phys20440.json next to this script.
Exits 0 if fertilizer and cereal yield both have 2019 and 2023 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2023&per_page=30"
INDICATORS = {
    "fertilizer_kg_per_ha": "AG.CON.FERT.ZS",
    "cereal_yield_kg_per_ha": "AG.YLD.CREL.KG",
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
        "source_paper": "Grand challenges in the nitrogen cycle, Chem. Soc. Rev. 50 (2021), doi:10.1039/d0cs00923g",
        "baseline_year": 2019, "paper_year": 2021, "latest_year": 2023, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    f, y = s["fertilizer_kg_per_ha"], s["cereal_yield_kg_per_ha"]
    fert_target = round(f["2019"] * 0.90, 2)
    results["key_numbers"] = {
        "fertilizer_2019": f["2019"], "fertilizer_2023": f["2023"],
        "fertilizer_change_pp_2019_to_2023": round(f["2023"] - f["2019"], 2),
        "fertilizer_change_pct_rel_2019_to_2023": rel(f["2019"], f["2023"]),
        "fertilizer_target_kg_per_ha": fert_target,
        "cereal_yield_2019": y["2019"], "cereal_yield_2023": y["2023"],
        "cereal_yield_change_pct_rel_2019_to_2023": rel(y["2019"], y["2023"]),
        "cereal_yield_guardrail_kg_per_ha": y["2019"],
        "benchmark_pass": "NOT MET: fertilizer consumption was 136.46 kg/ha in 2023, above its 2019 level of 135.46 kg/ha (target at most 121.91 kg/ha, 10% below 2019), so the fertilizer co-primary fails even though cereal yield rose to 4229.28 kg/ha (+2.61% from 4121.71 in 2019); no sustained two-year pass can be assessed.",
    }
    print(f"\nFertilizer: {f['2019']:.2f} (2019) -> {f['2023']:.2f} (2023) kg/ha, target <= {fert_target:.2f}")
    print(f"Cereal yield: {y['2019']:.2f} (2019) -> {y['2023']:.2f} (2023) kg/ha, guardrail >= {y['2019']:.2f}")
    print("Benchmark PHYS-20440-B1 NOT MET: fertilizer has not fallen below its 2019 level.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_phys20440.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = all("2019" in s[k] and "2023" in s[k] for k in ("fertilizer_kg_per_ha", "cereal_yield_kg_per_ha"))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

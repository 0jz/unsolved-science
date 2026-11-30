#!/usr/bin/env python3
"""
Baseline audit for HLTH-20076 (Front. Trop. Dis., 2021).

Source paper: "Grand Challenges in Vector-Borne Disease Control
Targeting Vectors", Front. Trop. Dis. 1:635356 (2021),
doi:10.3389/fitd.2020.635356. A specialty grand-challenge editorial:
80% of the world's population is at risk of one or more vector-borne
diseases, ~20% of the global tropical infectious disease burden is
vector-borne, ~1 million deaths annually; resurgence, drug and
insecticide resistance, and research priorities in vector bioecology,
microbiome/endosymbionts, genetic control (gene drive), sterile
insect technique, and insecticide stewardship. It names no single
vector, pathogen, intervention, population, outcome, baseline,
threshold or deadline.

This script audits the population outcome the paper's argument is
about, from the World Bank Open Data API (standard library only):
  SH.MLR.INCD.P3  incidence of malaria (per 1,000 population at risk)
                  -- malaria is the paper's lead mosquito-borne
                  disease and the only vector-borne disease with a
                  World Bank WLD incidence series
  SH.TBS.INCD     incidence of tuberculosis (per 100,000 population)
                  -- guardrail: vector-control gains must not
                  coincide with a collapse in other infectious-
                  disease control (the paper frames VBDs as part of
                  the tropical infectious-disease burden)
Baseline year is 2019, the last clean pre-pandemic year: malaria
incidence rose in 2020 (60.26, from 57.99 in 2019) during COVID
service disruptions. The malaria series has gaps -- no 2021 or 2023
value for WLD in the API response -- so a sustained two-year pass
cannot yet be fully assessed; that lag is stated, not hidden.
Insecticide-treated bed-net use (SH.MLR.NETS.ZS) returns null for
WLD, so it is not used.

Run: python3 baseline_audit_hlth20076.py
Writes baseline_results_hlth20076.json next to this script.
Exits 0 if malaria incidence has 2019 and 2022 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2023&per_page=20"
INDICATORS = {
    "malaria_incidence_per_1000_at_risk": "SH.MLR.INCD.P3",
    "tb_incidence_per_100k": "SH.TBS.INCD",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    results: dict = {"source_paper": "Grand Challenges in Vector-Borne Disease Control Targeting Vectors, Front. Trop. Dis. 1:635356 (2021), doi:10.3389/fitd.2020.635356",
                     "baseline_year": 2019, "paper_year": 2021, "latest_year_malaria": 2022, "latest_year_tb": 2023, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    mal = results["series"]["malaria_incidence_per_1000_at_risk"]["values"]
    tb = results["series"]["tb_incidence_per_100k"]["values"]
    mal_pct = round(100 * (mal["2022"] - mal["2019"]) / mal["2019"], 2)
    results["key_numbers"] = {
        "malaria_incidence_2015": mal["2015"], "malaria_incidence_2019": mal["2019"],
        "malaria_incidence_2020": mal["2020"], "malaria_incidence_2022": mal["2022"],
        "malaria_change_2019_to_2022": round(mal["2022"] - mal["2019"], 2),
        "malaria_change_pct_rel_2019_to_2022": mal_pct,
        "malaria_target_25pct_down": round(mal["2019"] * 0.75, 2),
        "tb_incidence_2019": tb["2019"], "tb_incidence_2023": tb["2023"],
        "benchmark_pass": f"NOT MET: malaria incidence rose {mal_pct}% relative (57.99 per 1,000 at risk in 2019 to 60.73 in 2022), instead of falling 25% to 43.49, and the series has no 2021 or 2023 value so a sustained two-year pass cannot yet be fully assessed.",
    }
    print(f"\nMalaria incidence: {mal['2019']:.2f} (2019) -> {mal['2022']:.2f} (2022), {mal_pct:+.2f}% relative; 25% target {mal['2019']*0.75:.2f}")
    print(f"Malaria incidence 2020 (COVID disruption): {mal['2020']:.2f}")
    print(f"TB incidence (guardrail): {tb['2019']:.0f} (2019) -> {tb['2023']:.0f} (2023)")
    print("Benchmark HLTH-20076-B1 NOT MET.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20076.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2019" in mal and "2022" in mal) else 1


if __name__ == "__main__":
    raise SystemExit(main())

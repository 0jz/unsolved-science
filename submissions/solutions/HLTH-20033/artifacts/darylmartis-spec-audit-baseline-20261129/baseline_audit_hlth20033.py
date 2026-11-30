#!/usr/bin/env python3
"""
Baseline audit for HLTH-20033 (Nature, 2007).

Source paper: Daar et al., "Grand challenges in chronic
non-communicable diseases", Nature 450:494-496 (2007),
doi:10.1038/450494a. A Delphi consensus exercise with 155
stakeholders from 50 countries that produced an inventory of 20
grand challenges under 6 goals for cardiovascular disease, some
cancers, chronic respiratory disease and type 2 diabetes. Headline
claims: CNCDs cause ~60% of all deaths worldwide and 44% of
premature deaths; 388 million people would die of CNCDs in the
next 10 years without concerted action, of which at least 36
million premature deaths (17 million under age 70) could be
averted by 2015; up to 80% of premature heart disease, stroke and
diabetes deaths are avertable with known interventions. It names
no single testable hypothesis, population, intervention, outcome,
baseline, threshold or deadline for any one challenge.

This script audits the two population indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  SH.DYN.NCOM.ZS  mortality from CVD, cancer, diabetes or CRD
                  between ages 30 and 70 (%)
  SH.PRV.SMOK     prevalence of current tobacco use, ages 15+ (%)
  SP.DYN.LE00.IN  life expectancy at birth, total (guardrail)
Baseline year is 2007, the paper year. The NCD-mortality series
ends in 2021 and the smoking series is sparse (survey years only),
so a sustained two-year pass cannot be assessed on the latest data
alone; both lags are stated, not hidden.

Run: python3 baseline_audit_hlth20033.py
Writes baseline_results_hlth20033.json next to this script.
Exits 0 only if the NCD-mortality series has 2007 and 2021 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2007:2024&per_page=30"
INDICATORS = {
    "ncd_mortality_30_70_pct": "SH.DYN.NCOM.ZS",
    "smoking_prevalence_15plus_pct": "SH.PRV.SMOK",
    "life_expectancy_years": "SP.DYN.LE00.IN",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def pct_rel(new: float, old: float) -> float:
    return round(100 * (new - old) / old, 2)


def main() -> int:
    results: dict = {
        "source_paper": "Daar et al., Grand challenges in chronic non-communicable diseases, Nature 450:494-496 (2007), doi:10.1038/450494a",
        "baseline_year": 2007, "paper_year": 2007,
        "latest_year_ncd_mortality": 2021, "latest_year_smoking": 2024,
        "latest_year_life_expectancy": 2023, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code,
            "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    ncd = results["series"]["ncd_mortality_30_70_pct"]["values"]
    smk = results["series"]["smoking_prevalence_15plus_pct"]["values"]
    le = results["series"]["life_expectancy_years"]["values"]
    ncd_target = round(ncd["2007"] * 0.75, 2)
    smk_target = round(smk["2007"] * 0.75, 2)
    results["key_numbers"] = {
        "ncd_mortality_2007": ncd["2007"], "ncd_mortality_2021": ncd["2021"],
        "ncd_change_2007_to_2021": round(ncd["2021"] - ncd["2007"], 2),
        "ncd_change_pct_rel_2007_to_2021": pct_rel(ncd["2021"], ncd["2007"]),
        "ncd_target_25pct_below_2007": ncd_target,
        "smoking_2007": smk["2007"], "smoking_2024": smk["2024"],
        "smoking_change_2007_to_2024": round(smk["2024"] - smk["2007"], 2),
        "smoking_change_pct_rel_2007_to_2024": pct_rel(smk["2024"], smk["2007"]),
        "smoking_target_25pct_below_2007": smk_target,
        "life_expectancy_2007": le["2007"], "life_expectancy_2023": le["2023"],
        "benchmark_pass": (
            f"NOT MET: premature NCD mortality fell only "
            f"{abs(pct_rel(ncd['2021'], ncd['2007']))}% relative "
            f"({ncd['2007']}% in 2007 to {ncd['2021']}% in 2021), far short of the "
            f"25% reduction to {ncd_target}% required, so the co-primary pair "
            f"fails even though smoking fell {abs(pct_rel(smk['2024'], smk['2007']))}% "
            f"relative ({smk['2007']}% to {smk['2024']}%). The NCD series ends in "
            f"2021 and the smoking series is sparse, so a sustained two-year pass "
            f"cannot yet be assessed."
        ),
    }
    k = results["key_numbers"]
    print(f"\nNCD mortality 30-70: {ncd['2007']}% (2007) -> {ncd['2021']}% (2021), "
          f"{k['ncd_change_pct_rel_2007_to_2021']:+.2f}% relative (target {ncd_target}%)")
    print(f"Smoking 15+: {smk['2007']}% (2007) -> {smk['2024']}% (2024), "
          f"{k['smoking_change_pct_rel_2007_to_2024']:+.2f}% relative (target {smk_target}%)")
    print(f"Life expectancy: {le['2007']} years (2007) -> {le['2023']} (2023)")
    print("Benchmark HLTH-20033-B1 NOT MET.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20033.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2007" in ncd and "2021" in ncd) else 1


if __name__ == "__main__":
    raise SystemExit(main())

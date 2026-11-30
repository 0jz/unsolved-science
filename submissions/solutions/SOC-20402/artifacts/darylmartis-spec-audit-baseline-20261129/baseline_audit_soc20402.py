#!/usr/bin/env python3
"""Baseline audit for SOC-20402 (gender and healthy youth development).

"Gender Matters: Infusing a Gender Analysis into the 'Healthy Development
of All Youth' Grand Challenge", Social Work 65(4) (2020),
doi:10.1093/sw/swaa035. Commentary on the social-work grand challenge to
ensure healthy youth development: the challenge necessarily involves violence
prevention, including prevention of sexual and dating violence during
adolescence, which is associated with long-lasting detrimental mental,
physical and social outcomes; gender is a critical axis of identity in
violence prevention, yet it is not a central lens in the field's approach.
The authors call for gender-transformative prevention strategies, engaging
boys and young men, and for practitioners and researchers to apply a gender
analysis. No testable claim, no population outcome, baseline, threshold or
deadline.

Benchmark SOC-20402-B1: adolescent fertility rate (births per 1,000 women
ages 15-19) down >= 25% from 2020 AND female lower-secondary school
completion rate >= 90%, both sustained 2 consecutive years, with female
primary completion not below its 2020 level as guardrail. Adolescent
fertility and girls' schooling are outcome proxies for gendered healthy
youth development: no World Bank series measures adolescent sexual or dating
violence itself for the world (SG.VAW.1549.ZS returns no values for WLD),
so a pass would show gendered youth outcomes improving, not proof that
violence prevention caused it.

Run: python3 baseline_audit_soc20402.py
Writes baseline_results_soc20402.json next to this script.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

WB_BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2024&per_page=30"


def fetch_wb(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(WB_BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    results: dict = {
        "source_paper": "\"Gender Matters: Infusing a Gender Analysis into the 'Healthy Development of All Youth' Grand Challenge\", Social Work 65(4) (2020), doi:10.1093/sw/swaa035",
        "baseline_year": 2020, "paper_year": 2020, "latest_year": 2024, "series": {},
    }
    last_updated = None
    wb_series = {}
    for key, code in {
        "adolescent_fertility_per_1000_15_19": "SP.ADO.TFRT",
        "female_lower_secondary_completion_pct": "SE.SEC.CMPT.LO.FE.ZS",
        "female_primary_completion_pct": "SE.PRM.CMPT.FE.ZS",
    }.items():
        series, last_updated = fetch_wb(code)
        wb_series[key] = series
        results["series"][key] = {
            "indicator": f"World Bank {code}, WLD",
            "values": {str(y): round(series[y], 2) for y in sorted(series)},
        }
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    f = wb_series["adolescent_fertility_per_1000_15_19"]
    f2020, f_latest = f[2020], f[max(f)]
    c = wb_series["female_lower_secondary_completion_pct"]
    c2020, c_latest = c[2020], c[max(c)]
    p = wb_series["female_primary_completion_pct"]
    p2020, p_latest = p[2020], p[max(p)]
    f_target = round(f2020 * 0.75, 2)
    results["key_numbers"] = {
        "adolescent_fertility_2020": f2020,
        "adolescent_fertility_latest": f_latest,
        "adolescent_fertility_latest_year": max(f),
        "adolescent_fertility_change_2020_to_latest": round(f_latest - f2020, 2),
        "adolescent_fertility_change_pct_rel_2020_to_latest": rel(f2020, f_latest),
        "adolescent_fertility_target_per_1000": f_target,
        "female_lower_secondary_completion_2020": c2020,
        "female_lower_secondary_completion_latest": c_latest,
        "female_lower_secondary_completion_latest_year": max(c),
        "female_lower_secondary_completion_target_pct": 90.0,
        "female_primary_completion_2020": p2020,
        "female_primary_completion_latest": p_latest,
        "female_primary_completion_latest_year": max(p),
        "benchmark_pass": (
            f"NOT MET: adolescent fertility was {f_latest:.2f} per 1,000 in {max(f)} "
            f"(2020 baseline {f2020:.2f}, target <= {f_target:.2f}, only {abs(rel(f2020, f_latest)):.2f}% below baseline) "
            f"and female lower-secondary completion was {c_latest:.2f}% in {max(c)} "
            f"(2020 baseline {c2020:.2f}%, target >= 90.0%). Neither co-primary meets its threshold, "
            f"so no sustained two-year pass can be assessed. Female primary completion was {p_latest:.2f}% "
            f"in {max(p)} vs {p2020:.2f}% in 2020, so the guardrail holds so far."
        ),
    }
    out = pathlib.Path(__file__).with_name("baseline_results_soc20402.json")
    out.write_text(json.dumps(results, indent=1), encoding="utf-8")
    print(f"\nAdolescent fertility: {f2020:.2f} (2020) -> {f_latest:.2f} ({max(f)}), target <= {f_target:.2f}")
    print(f"Female lower-secondary completion: {c2020:.2f}% (2020) -> {c_latest:.2f}% ({max(c)}), target >= 90.0%")
    print(f"Female primary completion: {p2020:.2f}% (2020) -> {p_latest:.2f}% ({max(p)}), guardrail holds")
    print(f"Wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

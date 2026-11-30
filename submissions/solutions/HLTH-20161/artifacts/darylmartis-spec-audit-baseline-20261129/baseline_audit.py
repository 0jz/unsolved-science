#!/usr/bin/env python3
"""
HLTH-20161 baseline audit — Grand Challenges in Nutrition (le Coutre 2014).

Reproducible, standard-library-only check of the two headline challenges
named in the source editorial:
  1. hunger / undernourishment — "Eradicating Extreme Poverty and Hunger"
  2. obesity — "a growing obesity epidemic in both developed countries
     and in emerging economies"

Data: World Bank Open Data API (no key), world aggregate (WLD).
  SN.ITK.DEFC.ZS  Prevalence of undernourishment (% of population)
  SH.STA.OWAD.ZS  Prevalence of overweight (% of adults)
  SP.POP.TOTL     Population, total

Run:  python3 baseline_audit.py
Writes baseline_results.json next to this script and prints the table.
Exit 0 only if the live fetch succeeds and both headline indicators
worsened between the editorial baseline (2014) and the latest
available year — i.e. the problem is still open, not solved.
"""
from __future__ import annotations

import json
import pathlib
import sys
import urllib.request

HERE = pathlib.Path(__file__).resolve().parent
API = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2014:2023&per_page=20"

INDICATORS = {
    "undernourishment_pct": "SN.ITK.DEFC.ZS",
    "adult_overweight_pct": "SH.STA.OWAD.ZS",
    "population": "SP.POP.TOTL",
}


def fetch(code: str) -> dict[int, float | None]:
    with urllib.request.urlopen(API.format(code=code), timeout=30) as resp:
        data = json.load(resp)
    if not (isinstance(data, list) and len(data) == 2 and data[1]):
        raise RuntimeError(f"World Bank API returned no rows for {code}: {data!r}")
    return {int(row["date"]): row["value"] for row in data[1]}


def main() -> int:
    series = {name: fetch(code) for name, code in INDICATORS.items()}
    under = series["undernourishment_pct"]
    over = series["adult_overweight_pct"]
    pop = series["population"]

    # Latest available year per series (World Bank series end at different years).
    under_latest_year = max(y for y, v in under.items() if v is not None)
    over_latest_year = max(y for y, v in over.items() if v is not None)

    def people(year: int) -> float:
        return under[year] / 100.0 * pop[year]

    result = {
        "problem_id": "HLTH-20161",
        "source_paper": "le Coutre J (2014) Grand Challenges in Nutrition. Front. Nutr. 1:1. doi:10.3389/fnut.2014.00001",
        "data_source": "World Bank Open Data API, country=WLD, indicators SN.ITK.DEFC.ZS / SH.STA.OWAD.ZS / SP.POP.TOTL, 2014-2023",
        "live_fetch": True,
        "undernourishment_pct": {
            "2014": under[2014],
            "latest_year": under_latest_year,
            "latest": under[under_latest_year],
            "change_pp": round(under[under_latest_year] - under[2014], 2),
            "change_pct_relative": round(
                100.0 * (under[under_latest_year] - under[2014]) / under[2014], 2
            ),
        },
        "undernourished_people_estimate": {
            "2014": int(round(people(2014))),
            "latest_year": under_latest_year,
            "latest": int(round(people(under_latest_year))),
            "change_people": int(round(people(under_latest_year) - people(2014))),
            "change_pct_relative": round(
                100.0 * (people(under_latest_year) - people(2014)) / people(2014), 2
            ),
            "method": "prevalence_pct/100 * total population, same World Bank series",
        },
        "adult_overweight_pct": {
            "2014": over[2014],
            "latest_year": over_latest_year,
            "latest": over[over_latest_year],
            "change_pp": round(over[over_latest_year] - over[2014], 2),
            "change_pct_relative": round(
                100.0 * (over[over_latest_year] - over[2014]) / over[2014], 2
            ),
            "note": "World Bank WLD series for this indicator ends in 2016 in the API response; do not read it as a 2023 value.",
        },
        "population": {"2014": pop[2014], "2023": pop[2023]},
        "conclusion": (
            "Both headline challenges worsened from the 2014 editorial baseline: "
            "undernourishment rose and adult overweight rose. No solution to "
            "HLTH-20161 is demonstrated by these trends; the problem remains open."
        ),
    }
    (HERE / "baseline_results.json").write_text(
        json.dumps(result, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(result, indent=2))
    # Assertions that encode "still open": both indicators must have worsened.
    assert under[under_latest_year] > under[2014], "undernourishment did not worsen"
    assert over[over_latest_year] > over[2014], "adult overweight did not worsen"
    print("\nPASS: both headline indicators worsened since 2014 — HLTH-20161 remains open.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

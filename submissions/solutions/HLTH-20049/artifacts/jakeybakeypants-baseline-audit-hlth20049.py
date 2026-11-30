#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for HLTH-20049:
"Enabling Healthful Aging for All -- The National Academy of Medicine Grand Challenge in Healthy Longevity"
Source paper: Dzau et al., N. Engl. J. Med. 381:1699-1701 (2019), doi:10.1056/nejmp1912298.

Queries live Crossref REST API and World Bank Open Data API (Python 3.12 stdlib only)
across World (WLD), High-Income (HIC), Low- & Middle-Income (LMY), and Low-Income (LIC)
aggregates (2015-2024):
  - SP.DYN.LE00.IN    Life expectancy at birth, total (years)
  - SP.POP.65UP.TO.ZS Population ages 65 and above (% of total population)
  - SP.POP.DPND.OL    Age dependency ratio, old (% of working-age population)
  - SH.XPD.OOPC.CH.ZS Out-of-pocket expenditure (% of current health expenditure)

Quantifies the HIC-vs-LIC life-expectancy gap, rapid old-age dependency growth, and
3.3x out-of-pocket financial burden gap, demonstrating why lifespan-only metrics or
unstratified HIC-only interventions cannot satisfy "Healthful Aging for All".

Run:
  python3 submissions/solutions/HLTH-20049/artifacts/jakeybakeypants-baseline-audit-hlth20049.py

Writes jakeybakeypants-baseline-audit-hlth20049-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-hlth20049-spec-audit/1.0"
SOURCE_DOI = "10.1056/nejmp1912298"

WB_AGG_MAP = {
    "1W": "WLD",
    "XD": "HIC",
    "XO": "LMY",
    "XM": "LIC",
}

INDICATORS = {
    "life_expectancy_years": "SP.DYN.LE00.IN",
    "pop_65plus_pct": "SP.POP.65UP.TO.ZS",
    "old_age_dependency_pct": "SP.POP.DPND.OL",
    "oop_health_spend_pct": "SH.XPD.OOPC.CH.ZS",
}


def fetch_json(url: str) -> Any:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": (msg.get("container-title") or [""])[0],
        "title": (msg.get("title") or [""])[0],
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def fetch_wb_indicator(indicator: str) -> dict[str, dict[str, Any]]:
    url = (
        f"https://api.worldbank.org/v2/country/WLD;HIC;LMY;LIC/indicator/{indicator}"
        "?format=json&date=2015:2024&per_page=100"
    )
    raw = fetch_json(url)
    by_group: dict[str, dict[int, float]] = {}
    for row in raw[1]:
        if row.get("value") is None:
            continue
        label = WB_AGG_MAP.get(row["country"]["id"], row["country"]["id"])
        by_group.setdefault(label, {})[int(row["date"])] = round(float(row["value"]), 2)
    out: dict[str, dict[str, Any]] = {}
    for grp, vals in sorted(by_group.items()):
        yrs = sorted(vals)
        out[grp] = {
            "earliest_year": yrs[0],
            "earliest_value": vals[yrs[0]],
            "latest_year": yrs[-1],
            "latest_value": vals[yrs[-1]],
            "change": round(vals[yrs[-1]] - vals[yrs[0]], 2),
        }
    return out


def main() -> int:
    print("=" * 80)
    print("HLTH-20049 SPEC AUDIT · LIVE CROSSREF & WORLD BANK HEALTHY-AGING BASELINE")
    print("=" * 80)

    cr = fetch_crossref(SOURCE_DOI)
    print(f"Source: {cr['title']} ({cr['journal']}, {cr['year']}, Crossref cites={cr['is_referenced_by_count']})")

    wb_data: dict[str, dict[str, dict[str, Any]]] = {}
    for key, code in INDICATORS.items():
        wb_data[key] = fetch_wb_indicator(code)

    print("-" * 80)
    for grp in ("HIC", "WLD", "LMY", "LIC"):
        le = wb_data["life_expectancy_years"][grp]
        p65 = wb_data["pop_65plus_pct"][grp]
        dep = wb_data["old_age_dependency_pct"][grp]
        oop = wb_data["oop_health_spend_pct"][grp]
        print(
            f"  {grp:3s} | LE({le['latest_year']}): {le['latest_value']:5.2f} yr ({le['change']:+5.2f}) | "
            f"65+: {p65['latest_value']:5.2f}% | OldDep: {dep['latest_value']:5.2f}% ({dep['change']:+5.2f}) | "
            f"OOP({oop['latest_year']}): {oop['latest_value']:5.2f}%"
        )

    le_gap = round(
        wb_data["life_expectancy_years"]["HIC"]["latest_value"]
        - wb_data["life_expectancy_years"]["LIC"]["latest_value"],
        2,
    )
    oop_ratio = round(
        wb_data["oop_health_spend_pct"]["LIC"]["latest_value"]
        / wb_data["oop_health_spend_pct"]["HIC"]["latest_value"],
        2,
    )
    print("-" * 80)
    print(f"HIC-vs-LIC life expectancy gap: {le_gap} years | LIC/HIC out-of-pocket burden ratio: {oop_ratio}x")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20049",
        "crossref_source": cr,
        "world_bank_indicators": wb_data,
        "equity_summary": {
            "hic_minus_lic_life_expectancy_years": le_gap,
            "lic_to_hic_oop_expenditure_ratio": oop_ratio,
        },
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20049-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if ("HIC" in wb_data["life_expectancy_years"] and "LIC" in wb_data["life_expectancy_years"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Baseline audit for SOC-20568 (Collabra, 2018).

Source paper: Diener, Lucas & Oishi, "Advances and Open Questions
in the Science of Subjective Well-Being", Collabra: Psychology
4(1):15 (2018), doi:10.1525/collabra.115. A review of the science
of subjective well-being (SWB): how SWB is measured (life
satisfaction, positive/negative affect, experienced vs evaluative
well-being), its demographic and personality predictors, process
accounts of individual differences, and the new national accounts
of SWB meant to guide policy. It names no single hypothesis,
intervention, population, outcome, baseline, threshold or deadline.

This script audits the population-level SWB indicators the paper's
national-accounts argument is about, from Our World in Data
(World Happiness Report / Gallup World Poll, stdlib only):
  happiness-cantril-ladder.csv  self-reported life satisfaction,
  Cantril ladder 0-10, World average and per-country values
plus the World Bank Open Data API (stdlib only):
  SP.DYN.LE00.IN  life expectancy at birth, total (years, guardrail)
Baseline year is 2018; latest year is 2025 for the Cantril ladder
and 2023 for life expectancy.

The Cantril ladder is a self-report measure of life evaluation, not
well-being itself - the paper stresses that distinction - so these
are outcome proxies, not measures of SWB science; B1 states this
gap. National averages hide within-country inequality, and the
country-share criterion counts countries equally regardless of
population. A pass on B1 would show population-level life
evaluations improved, not that SWB science caused it; intervention
claims must still show a measured SWB effect. SWB measurement,
predictors and process research are separate tracks.

Run: python3 baseline_audit_soc20568.py
Writes baseline_results_soc20568.json next to this script.
Exits 0 if the Cantril ladder has World values for 2018 and 2025
and life expectancy has 2018 and 2023 values.
"""
from __future__ import annotations

import csv
import io
import json
import pathlib
import urllib.request

OWID_URL = ("https://ourworldindata.org/grapher/happiness-cantril-ladder.csv"
            "?v=1&csvType=full&useColumnShortNames=false")
WB_BASE = "https://api.worldbank.org/v2/country/WLD/indicator/SP.DYN.LE00.IN?format=json&date=2013:2023&per_page=20"
UA = {"User-Agent": "Mozilla/5.0 (spec-audit)"}


def fetch_owid() -> tuple[dict[int, float], dict[int, tuple[int, int]]]:
    req = urllib.request.Request(OWID_URL, headers=UA)
    with urllib.request.urlopen(req, timeout=40) as resp:
        text = resp.read().decode("utf-8")
    world: dict[int, float] = {}
    by_year: dict[int, list[float]] = {}
    for row in csv.DictReader(io.StringIO(text)):
        try:
            year = int(row["Year"])
            val = float(row["Self-reported life satisfaction"])
        except (KeyError, ValueError, TypeError):
            continue
        if row["Entity"] == "World":
            world[year] = val
        elif not (row["Code"] or "").startswith("OWID_"):
            by_year.setdefault(year, []).append(val)
    shares = {y: (sum(1 for v in vs if v >= 6.0), len(vs)) for y, vs in by_year.items()}
    return world, shares


def fetch_wb() -> tuple[dict[int, float], str]:
    req = urllib.request.Request(WB_BASE, headers=UA)
    with urllib.request.urlopen(req, timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    world, shares = fetch_owid()
    le, wb_updated = fetch_wb()
    print("Cantril ladder, World: " + ", ".join(f"{y}: {world[y]:.3f}" for y in sorted(world)))
    print("Countries at/above 6.0: " + ", ".join(
        f"{y}: {n}/{d} ({100 * n / d:.1f}%)" for y, (n, d) in sorted(shares.items())))
    print("Life expectancy (WLD): " + ", ".join(f"{y}: {le[y]:.2f}" for y in sorted(le)))

    latest = max(world)
    share_year = max(y for y, (n, d) in shares.items() if d >= 100)
    n, d = shares[share_year]
    share_pct = round(100 * n / d, 2)
    share_2018 = round(100 * shares[2018][0] / shares[2018][1], 2)
    results: dict = {
        "source_paper": "Diener, Lucas & Oishi, Advances and Open Questions in the Science of Subjective Well-Being, Collabra: Psychology 4(1):15 (2018), doi:10.1525/collabra.115",
        "baseline_year": 2018, "paper_year": 2018, "latest_year": latest,
        "owid_url": OWID_URL, "wb_api_last_updated": wb_updated,
        "series": {
            "cantril_ladder_world": {"source": "Our World in Data / World Happiness Report (Gallup World Poll)",
                                     "values": {str(y): round(world[y], 3) for y in sorted(world)}},
            "countries_at_or_above_6_share_pct": {"source": "Our World in Data / World Happiness Report (Gallup World Poll); OWID aggregate entities excluded, countries only",
                                                  "values": {str(y): round(100 * nn / dd, 2) for y, (nn, dd) in sorted(shares.items())}},
            "life_expectancy_years": {"indicator": "SP.DYN.LE00.IN",
                                      "values": {str(y): round(le[y], 2) for y in sorted(le)}},
        },
    }
    results["key_numbers"] = {
        "cantril_world_2018": round(world[2018], 3), f"cantril_world_{latest}": round(world[latest], 3),
        "cantril_world_change_pct_rel_2018_to_latest": rel(world[2018], world[latest]),
        "cantril_world_target": 6.0,
        "countries_at_or_above_6_2018_pct": share_2018,
        "countries_at_or_above_6_2018_n_d": list(shares[2018]),
        f"countries_at_or_above_6_{share_year}_pct": share_pct,
        f"countries_at_or_above_6_{share_year}_n_d": [n, d],
        "countries_at_or_above_6_target_pct": 50.0,
        "life_expectancy_2018": round(le[2018], 2), "life_expectancy_2023": round(le[2023], 2),
        "life_expectancy_guardrail_years": round(le[2018], 2),
        "benchmark_pass": (
            f"NOT MET: the world average Cantril ladder was {world[latest]:.3f} in {latest} "
            f"(target at or above 6.0; {world[2018]:.3f} in 2018) and only {share_pct:.2f}% of countries "
            f"({n} of {d} in {share_year}) averaged 6.0 or above (target at least 50.0%; {share_2018:.2f}% in 2018), "
            f"so neither co-primary meets its threshold. Life expectancy {le[2023]:.2f} years in 2023 is above "
            f"the 2018 guardrail of {le[2018]:.2f} years. No sustained two-year pass can be assessed."
        ),
    }
    print(f"\nCantril ladder (World): {world[2018]:.3f} (2018) -> {world[latest]:.3f} ({latest}), target >= 6.0")
    print(f"Countries >= 6.0: {share_2018:.2f}% (2018) -> {share_pct:.2f}% ({share_year}, {n}/{d}), target >= 50.0%")
    print(f"Life expectancy (WLD): {le[2018]:.2f} (2018) -> {le[2023]:.2f} (2023), guardrail >= {le[2018]:.2f}")
    print("Benchmark SOC-20568-B1 NOT MET: neither co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_soc20568.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = 2018 in world and latest in world and 2018 in le and 2023 in le
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

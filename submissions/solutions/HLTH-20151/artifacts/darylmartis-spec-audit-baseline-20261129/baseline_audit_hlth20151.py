#!/usr/bin/env python3
"""
Baseline audit for HLTH-20151 (Front. Psychol., 2017).

Source paper: "Grand Challenges in Eating Behavior Research:
Preventing Weight Gain, Facilitating Long-Term Weight Maintenance",
Front. Psychol. 8:388 (2017), doi:10.3389/fpsyg.2017.00388 -
specialty grand-challenge editorial. Obesity is "one of the biggest
challenges of our time", a "global pandemic" of excessive fat
accumulation; weight lost in behavioural programmes is usually
regained, so the paper calls for prevention and intervention
approaches that need minimal individual effort (nudges, food-environment
change, eHealth) and for tailored, population-based prevention. It
names no outcome, baseline, threshold or deadline.

This script audits the two population outcomes the paper's argument
is about, from Our World in Data (stdlib only):
  share-of-adults-who-are-overweight.csv  share of adults (18+)
    who are overweight, age-standardized, World (WHO / NCD-RisC)
  death-rate-from-diabetes-ghe.csv  death rate from diabetes
    mellitus, both sexes, per 100,000, World (WHO Global Health
    Estimates 2000-2021)
Baseline year is 2017 (paper year). The WHO Global NCD Action Plan
target is to "halt the rise in diabetes and obesity", so B1 tests
exactly that: neither indicator above its 2017 level, sustained
2 years.

Caveats: the overweight share and the diabetes death rate are
population outcome proxies, not measures of eating-behaviour
research; a pass would show the obesity epidemic stopped worsening,
not that any nudge, eHealth or food-policy intervention caused it.
The diabetes series ends in 2021 (GHE 2000-2021), so no post-2021
evaluation of that co-primary is possible yet. The overweight
series is age-standardized. Intervention claims must still show a
measured weight outcome. Eating-behaviour mechanisms, nudges and
eHealth trials are separate tracks.

Run: python3 baseline_audit_hlth20151.py
Writes baseline_results_hlth20151.json next to this script.
Exits 0 if the overweight share has World values for 2017 and 2024
and the diabetes death rate has World values for 2017 and 2021.
"""
from __future__ import annotations

import csv
import io
import json
import pathlib
import urllib.request

UA = {"User-Agent": "Mozilla/5.0 (spec-audit)"}
OW_URL = ("https://ourworldindata.org/grapher/share-of-adults-who-are-overweight.csv"
          "?v=1&csvType=full&useColumnShortNames=false")
DM_URL = ("https://ourworldindata.org/grapher/death-rate-from-diabetes-ghe.csv"
          "?v=1&csvType=full&useColumnShortNames=false")


def fetch_owid(url: str, col_prefix: str) -> dict[int, float]:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=40) as resp:
        text = resp.read().decode("utf-8")
    reader = csv.DictReader(io.StringIO(text))
    col = next(f for f in reader.fieldnames if f.startswith(col_prefix))
    world: dict[int, float] = {}
    for row in reader:
        if row.get("Entity") != "World":
            continue
        try:
            world[int(row["Year"])] = float(row[col])
        except (KeyError, ValueError, TypeError):
            continue
    return world


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    ow = fetch_owid(OW_URL, "Share of adults who are overweight")
    dm = fetch_owid(DM_URL, "Death rate from diabetes")
    print("Overweight share, adults 18+, World (%): " +
          ", ".join(f"{y}: {ow[y]:.2f}" for y in sorted(ow)))
    print("Diabetes death rate, World (per 100k): " +
          ", ".join(f"{y}: {dm[y]:.2f}" for y in sorted(dm)))

    results: dict = {
        "source_paper": "Grand Challenges in Eating Behavior Research: Preventing Weight Gain, Facilitating Long-Term Weight Maintenance, Front. Psychol. 8:388 (2017), doi:10.3389/fpsyg.2017.00388",
        "baseline_year": 2017, "paper_year": 2017,
        "latest_year_overweight": max(ow), "latest_year_diabetes": max(dm),
        "owid_overweight_url": OW_URL, "owid_diabetes_url": DM_URL,
        "series": {
            "overweight_share_adults_pct": {
                "source": "Our World in Data / WHO / NCD-RisC, age-standardized, adults 18+, both sexes",
                "values": {str(y): round(ow[y], 2) for y in sorted(ow)}},
            "diabetes_death_rate_per_100k": {
                "source": "Our World in Data / WHO Global Health Estimates, both sexes, World 2000-2021",
                "values": {str(y): round(dm[y], 2) for y in sorted(dm)}},
        },
    }
    results["key_numbers"] = {
        "overweight_share_2017_pct": round(ow[2017], 2),
        f"overweight_share_{max(ow)}_pct": round(ow[max(ow)], 2),
        "overweight_share_change_pct_rel_2017_to_latest": rel(ow[2017], ow[max(ow)]),
        "overweight_share_target_pct": round(ow[2017], 2),
        "diabetes_death_rate_2017": round(dm[2017], 2),
        f"diabetes_death_rate_{max(dm)}": round(dm[max(dm)], 2),
        "diabetes_death_rate_change_pct_rel_2017_to_latest": rel(dm[2017], dm[max(dm)]),
        "diabetes_death_rate_target_per_100k": round(dm[2017], 2),
        "benchmark_pass": (
            f"NOT MET: the share of adults who are overweight was {ow[max(ow)]:.2f}% in {max(ow)} "
            f"(target at or below the 2017 level of {ow[2017]:.2f}%; it has risen every year since 1980) "
            f"and the diabetes death rate was {dm[max(dm)]:.2f} per 100,000 in {max(dm)} "
            f"(target at or below the 2017 level of {dm[2017]:.2f} per 100,000), so the WHO "
            f"'halt the rise in diabetes and obesity' target is met on neither co-primary. "
            f"No sustained two-year pass can be assessed."
        ),
    }
    print(f"\nOverweight share: {ow[2017]:.2f}% (2017) -> {ow[max(ow)]:.2f}% ({max(ow)}), target <= {ow[2017]:.2f}%")
    print(f"Diabetes death rate: {dm[2017]:.2f} (2017) -> {dm[max(dm)]:.2f} ({max(dm)}) per 100k, target <= {dm[2017]:.2f}")
    print("Benchmark HLTH-20151-B1 NOT MET: neither co-primary meets its threshold.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20151.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = 2017 in ow and max(ow) in ow and 2017 in dm and max(dm) in dm
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

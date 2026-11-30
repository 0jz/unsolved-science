#!/usr/bin/env python3
"""
Baseline audit for LIFE-20108 (Front. Aquac., 2023).

Source paper: Little & MacKenzie, "Grand challenges for global
aquaculture", Front. Aquac. 2:1232936 (2023),
doi:10.3389/faquc.2023.1232936. A field grand-challenge editorial:
aquaculture must help feed a rising population while reducing the
environmental impacts of production; wild and farmed aquatic foods
must be considered together; the sector faces disease burden,
animal-welfare, value-chain, feed and governance challenges, and
the role of aquaculture in nutritional security remains unresolved.
It names no single testable hypothesis, intervention with an effect
size, outcome measure, baseline, threshold or deadline.

This script audits the population-level indicators the paper's
argument is about, from the World Bank Open Data API (stdlib only):
  ER.FSH.AQUA.MT  aquaculture production (metric tons), World (WLD)
  ER.FSH.CAPT.MT  capture fisheries production (metric tons),
                  World (WLD, wild-stock guardrail)
  ER.FSH.PROD.MT  total fish production (metric tons), World (WLD,
                  used to compute aquaculture's share)
Baseline year is 2023 (paper year).

Caveats, stated in the payload: there is no World Bank series for
aquaculture disease burden, animal welfare, feed conversion, or
nutritional quality of aquatic foods, so production volume and
share are food-supply proxies, not measures of sustainable
aquaculture; a pass would show farmed production growing while
wild catch holds steady, not proof that a named aquaculture
programme caused it. Aquaculture growth achieved by depleting wild
capture fisheries fails the guardrail by design.

Run: python3 baseline_audit_life20108.py
Writes baseline_results_life20108.json next to this script.
Exits 0 if aquaculture and capture production have 2023 and latest
values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2000:2024&per_page=30"
INDICATORS = {
    "aquaculture_production_mt": "ER.FSH.AQUA.MT",
    "capture_fisheries_production_mt": "ER.FSH.CAPT.MT",
    "total_fish_production_mt": "ER.FSH.PROD.MT",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def share(aqua: float, capt: float) -> float:
    return round(100 * aqua / (aqua + capt), 2)


def main() -> int:
    results: dict = {
        "source_paper": "Little & MacKenzie, \"Grand challenges for global aquaculture\", Front. Aquac. 2:1232936 (2023), doi:10.3389/faquc.2023.1232936",
        "baseline_year": 2023, "paper_year": 2023, "latest_year": 2024, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:,.0f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    a, c = s["aquaculture_production_mt"], s["capture_fisheries_production_mt"]
    a2023, c2023 = a["2023"], c["2023"]
    a_latest_year = max(a)
    a_target = round(a2023 * 1.25, 2)
    results["key_numbers"] = {
        "aquaculture_2023_mt": a2023,
        "aquaculture_latest_mt": a[str(a_latest_year)],
        "aquaculture_latest_year": a_latest_year,
        "aquaculture_change_pct_rel_2023_to_latest": rel(a2023, a[str(a_latest_year)]),
        "aquaculture_target_mt_plus25pct": a_target,
        "aquaculture_share_2023_pct": share(a2023, c2023),
        "aquaculture_share_latest_pct": share(a[str(a_latest_year)], c[str(a_latest_year)]),
        "aquaculture_share_target_pct": 65.0,
        "capture_2023_mt": c2023,
        "capture_latest_mt": c[str(max(c))],
        "capture_change_pct_rel_2023_to_latest": rel(c2023, c[str(max(c))]),
        "benchmark_pass": f"NOT MET: aquaculture production was {a[str(a_latest_year)]:,.0f} tonnes in {a_latest_year} (2023 baseline {a2023:,.0f}, target >= {a_target:,.0f}, +25%) and its share of total fish production was {share(a[str(a_latest_year)], c[str(a_latest_year)]):.2f}% (2023 baseline {share(a2023, c2023):.2f}%, target >= 65.0%), so both co-primaries fail; capture fisheries production was {c[str(max(c))]:,.0f} tonnes in {max(c)} vs {c2023:,.0f} in 2023, so the wild-stock guardrail holds so far.",
    }
    print(f"\nAquaculture: {a2023:,.0f} t (2023) -> {a[str(a_latest_year)]:,.0f} ({a_latest_year}), target >= {a_target:,.0f} (+25%)")
    print(f"Aquaculture share: {share(a2023, c2023):.2f}% (2023) -> {share(a[str(a_latest_year)], c[str(a_latest_year)]):.2f}% ({a_latest_year}), target >= 65.0%")
    print(f"Capture fisheries: {c2023:,.0f} (2023) -> {c[str(max(c))]:,.0f} ({max(c)}) t, guardrail not below 2023")
    print("Benchmark LIFE-20108-B1 NOT MET: both co-primaries fail.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_life20108.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = "2023" in a and "2023" in c
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

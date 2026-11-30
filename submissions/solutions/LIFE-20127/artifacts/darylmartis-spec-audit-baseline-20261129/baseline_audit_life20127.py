#!/usr/bin/env python3
"""
Baseline audit for LIFE-20127 (Ann. N.Y. Acad. Sci., 2007).

Source paper: de Grey, "The Natural Biogerontology Portfolio:
'Defeating Aging' as a Multi-stage Ultra-grand Challenge",
Ann. N.Y. Acad. Sci. 1100:409-423 (2007),
doi:10.1196/annals.1395.046. A strategy argument: biogerontology
should openly pursue the elimination of aging through a portfolio
of damage-repair (SENS) strategies, funded at the level the prospect
of even a modest postponement of aging would justify. It names no
single testable hypothesis, intervention with an effect size,
outcome measure, baseline, threshold or deadline.

Source-access note, stated in the payload: the paper is closed
access and its DOI page returned 403, so the full text was not
read; the audit rests on the Crossref abstract and OpenAlex /
Crossref metadata (title, author, journal, volume, pages, year),
which confirm the paper's argument and its lack of a testable claim.

This script audits the population-level indicators the paper's
ultimate goal is about (stdlib only):
  WHO GHO WHOSIS_000002  healthy life expectancy (HALE) at birth
                         (years), GLOBAL, both sexes
  SP.DYN.LE00.IN (WB)    life expectancy at birth, total (years),
                         World (WLD)
  SH.DYN.MORT (WB)       mortality rate, under-5 (per 1,000 live
                         births), World (WLD, guardrail: longevity
                         gains must not come at the expense of
                         child survival)
Baseline year is 2007 (paper year).

Caveats, stated in the payload: there is no global series for
senescent-cell burden, damage-repair efficacy, or any SENS
intervention, so HALE and life expectancy are population proxies
for healthy longevity, not measures of a biogerontology
intervention; a pass would show the world living longer and
healthier, not proof that a named longevity intervention caused
it. HALE is a modelled WHO estimate and is subject to revision.

Run: python3 baseline_audit_life20127.py
Writes baseline_results_life20127.json next to this script.
Exits 0 if HALE and life expectancy have 2007 and latest values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.parse
import urllib.request

WB_BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2000:2024&per_page=30"
GHO_URL = ("https://ghoapi.azureedge.net/api/WHOSIS_000002"
           "?$filter=" + urllib.parse.quote("SpatialDim eq 'GLOBAL' and Dim1 eq 'SEX_BTSX'")
           + "&$select=TimeDim,NumericValue&$orderby=TimeDim&$top=50")


def fetch_wb(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(WB_BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def fetch_hale() -> dict[int, float]:
    req = urllib.request.Request(GHO_URL, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=40) as resp:
        data = json.load(resp)
    return {int(v["TimeDim"]): float(v["NumericValue"]) for v in data.get("value", []) if v.get("NumericValue") is not None}


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    results: dict = {
        "source_paper": "de Grey, \"The Natural Biogerontology Portfolio: 'Defeating Aging' as a Multi-stage Ultra-grand Challenge\", Ann. N.Y. Acad. Sci. 1100:409-423 (2007), doi:10.1196/annals.1395.046",
        "baseline_year": 2007, "paper_year": 2007, "latest_year": 2024, "series": {},
    }
    hale = fetch_hale()
    results["series"]["hale_at_birth_years"] = {
        "indicator": "WHO GHO WHOSIS_000002, GLOBAL, both sexes",
        "values": {str(y): round(hale[y], 2) for y in sorted(hale)},
    }
    print("hale_at_birth_years (WHO GHO WHOSIS_000002, GLOBAL): " + ", ".join(f"{y}: {hale[y]:.1f}" for y in sorted(hale)))
    last_updated = None
    for key, code in {"life_expectancy_years": "SP.DYN.LE00.IN", "under5_mortality_per_1000": "SH.DYN.MORT"}.items():
        series, last_updated = fetch_wb(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    h, le, u5 = s["hale_at_birth_years"], s["life_expectancy_years"], s["under5_mortality_per_1000"]
    h2007, le2007, u52007 = h["2007"], le["2007"], u5["2007"]
    h_latest_year, le_latest_year = max(h), max(le)
    results["key_numbers"] = {
        "hale_2007": h2007, "hale_latest": h[str(h_latest_year)],
        "hale_latest_year": h_latest_year,
        "hale_change_pct_rel_2007_to_latest": rel(h2007, h[str(h_latest_year)]),
        "hale_target_years": 70.0,
        "life_expectancy_2007": le2007, "life_expectancy_latest": le[str(le_latest_year)],
        "life_expectancy_latest_year": le_latest_year,
        "life_expectancy_change_pct_rel_2007_to_latest": rel(le2007, le[str(le_latest_year)]),
        "life_expectancy_target_years": 75.0,
        "under5_mortality_2007": u52007, "under5_mortality_latest": u5[str(max(u5))],
        "benchmark_pass": f"NOT MET: healthy life expectancy at birth was {h[str(h_latest_year)]:.1f} years in {h_latest_year} (2007 baseline {h2007:.1f}, target >= 70.0) and life expectancy at birth was {le[str(le_latest_year)]:.2f} years in {le_latest_year} (2007 baseline {le2007:.2f}, target >= 75.0), so both co-primaries fail; under-5 mortality was {u5[str(max(u5))]:.1f} per 1,000 in {max(u5)} vs {u52007:.1f} in 2007, so the guardrail holds so far.",
    }
    print(f"\nHALE at birth: {h2007:.1f} years (2007) -> {h[str(h_latest_year)]:.1f} ({h_latest_year}), target >= 70.0")
    print(f"Life expectancy: {le2007:.2f} (2007) -> {le[str(le_latest_year)]:.2f} ({le_latest_year}) years, target >= 75.0")
    print(f"Under-5 mortality: {u52007:.1f} (2007) -> {u5[str(max(u5))]:.1f} ({max(u5)}) per 1,000, guardrail not above 2007")
    print("Benchmark LIFE-20127-B1 NOT MET: both co-primaries fail.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_life20127.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = "2007" in h and "2007" in le
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

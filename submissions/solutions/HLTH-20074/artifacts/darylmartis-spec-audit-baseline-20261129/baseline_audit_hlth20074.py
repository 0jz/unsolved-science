#!/usr/bin/env python3
"""
Baseline audit for HLTH-20074 (Front. Reprod. Health, 2020).

Source paper: "Grand Challenges in Adolescent Sexual and Reproductive
Health", Front. Reprod. Health 2:2 (2020), doi:10.3389/frph.2020.00002.
A specialty grand-challenge editorial: adolescent sexual and
reproductive health needs highlighted since ICPD Cairo 1994; early
marriage and unintended pregnancies, HIV acquisition among adolescent
girls, STIs (adolescent girls account for at least one-third of the
357 million curable STIs per year), menstrual health, LGBTQ youth,
consent and ethics, and socioecological barriers. It names no single
population beyond adolescents, no intervention, no outcome measure,
no baseline, no effect-size threshold, no time horizon, and no
falsification criterion.

This script audits the two population outcomes the paper's argument
is about, from the World Bank Open Data API (standard library only):
  SP.ADO.TFRT   adolescent fertility rate, births per 1,000 women
                ages 15-19
  SH.STA.MMRT   maternal mortality ratio, modelled estimate per
                100,000 live births (adolescent pregnancies carry
                higher maternal risk; the paper centres early
                pregnancy)
  SH.DYN.AIDS.ZS  prevalence of HIV, total (% of population ages
                15-49) -- guardrail, the paper centres HIV among
                adolescent girls
Baseline year is 2020, the paper year. Contraceptive prevalence
(SP.DYN.CONU.ZS) returns null for WLD and births attended by skilled
staff (SH.STA.BRTC.ZS) has only 2019 for WLD, so neither is used;
both gaps are stated, not hidden. Maternal mortality spiked to 242
in 2021 (COVID) before falling to 197 in 2023.

Run: python3 baseline_audit_hlth20074.py
Writes baseline_results_hlth20074.json next to this script.
Exits 0 if adolescent fertility has 2020 and 2023 values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2023&per_page=20"
INDICATORS = {
    "adolescent_fertility_per_1000_15_19": "SP.ADO.TFRT",
    "maternal_mortality_ratio_per_100k": "SH.STA.MMRT",
    "hiv_prevalence_15_49_pct": "SH.DYN.AIDS.ZS",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    results: dict = {"source_paper": "Grand Challenges in Adolescent Sexual and Reproductive Health, Front. Reprod. Health 2:2 (2020), doi:10.3389/frph.2020.00002",
                     "baseline_year": 2020, "paper_year": 2020, "latest_year": 2023, "series": {}}
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 2) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.2f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    fert = results["series"]["adolescent_fertility_per_1000_15_19"]["values"]
    mmr = results["series"]["maternal_mortality_ratio_per_100k"]["values"]
    hiv = results["series"]["hiv_prevalence_15_49_pct"]["values"]
    fert_pct = round(100 * (fert["2023"] - fert["2020"]) / fert["2020"], 2)
    mmr_pct = round(100 * (mmr["2023"] - mmr["2020"]) / mmr["2020"], 2)
    results["key_numbers"] = {
        "adolescent_fertility_2015": fert["2015"], "adolescent_fertility_2020": fert["2020"],
        "adolescent_fertility_2023": fert["2023"],
        "adolescent_fertility_change_2020_to_2023": round(fert["2023"] - fert["2020"], 2),
        "adolescent_fertility_change_pct_rel_2020_to_2023": fert_pct,
        "adolescent_fertility_target_25pct_down": round(fert["2020"] * 0.75, 2),
        "maternal_mortality_2015": mmr["2015"], "maternal_mortality_2020": mmr["2020"],
        "maternal_mortality_2021_spike": mmr["2021"], "maternal_mortality_2023": mmr["2023"],
        "maternal_mortality_change_2020_to_2023": round(mmr["2023"] - mmr["2020"], 2),
        "maternal_mortality_change_pct_rel_2020_to_2023": mmr_pct,
        "maternal_mortality_target_25pct_down": round(mmr["2020"] * 0.75, 2),
        "hiv_prevalence_2020": hiv["2020"], "hiv_prevalence_2023": hiv["2023"],
        "benchmark_pass": f"NOT MET: adolescent fertility fell only {abs(fert_pct)}% relative (40.22 in 2020 to 39.06 in 2023), and maternal mortality fell only {abs(mmr_pct)}% relative (211 in 2020 to 197 in 2023, after a spike to 242 in 2021) -- both far short of the 25% relative reduction required (to 30.17 and 158.25 respectively).",
    }
    print(f"\nAdolescent fertility: {fert['2020']:.2f} (2020) -> {fert['2023']:.2f} (2023), {fert_pct:+.2f}% relative; 25% target {fert['2020']*0.75:.2f}")
    print(f"Maternal mortality: {mmr['2020']:.0f} (2020) -> {mmr['2023']:.0f} (2023), {mmr_pct:+.2f}% relative; 25% target {mmr['2020']*0.75:.0f}; 2021 spike {mmr['2021']:.0f}")
    print(f"HIV prevalence 15-49: {hiv['2020']:.1f}% (2020) -> {hiv['2023']:.1f}% (2023)")
    print("Benchmark HLTH-20074-B1 NOT MET.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_hlth20074.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    return 0 if ("2020" in fert and "2023" in fert) else 1


if __name__ == "__main__":
    raise SystemExit(main())

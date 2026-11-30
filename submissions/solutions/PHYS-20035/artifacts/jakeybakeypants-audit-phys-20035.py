#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20035 (Traffic air-quality modeling).

1. Queries live Crossref and OpenAlex APIs for the target review article
   (Atmospheric Pollution Research 2019/2020, DOI 10.1016/j.apr.2019.11.018)
   to verify exact metadata, document type, and citation counts.
2. Runs deterministic emissions-and-dispersion checks exposing two loopholes
   in unspecified traffic air-quality benchmarks:
   (a) AADT-only aggregation blindness: two corridors with identical AADT =
       20,000 veh/day—a 2% HDV boulevard vs. a 20% HDV freight arterial
       (e_car = 0.25 g/km, e_hdv = 3.50 g/km NOx)—differ 2.8571x in actual
       NOx line-source emission rate (72.92 vs. 208.33 ug/(m*s)).
   (b) Diurnal rush-hour + Pasquill-Gifford stability coupling: combining a
       2.2x rush-hour volume peak, a 1.8x stop-and-go congestion emission
       factor, and night/morning stable boundary layer (Class F, u=1.5 m/s,
       sigma_z=2.5 m vs. Class C neutral u=4.0 m/s, sigma_z=6.0 m -> 6.40x
       Gaussian line-source factor) yields a >11x street-level concentration
       spike invisible to daily-mean AADT averages.
"""

from __future__ import annotations

import json
import math
import urllib.error
import urllib.parse
import urllib.request


def fetch_crossref_doi(doi: str) -> dict:
    encoded = urllib.parse.quote(doi, safe="")
    url = f"https://api.crossref.org/works/{encoded}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            msg = json.loads(resp.read().decode("utf-8"))["message"]
        return {
            "doi": msg.get("DOI"),
            "year": (msg.get("issued", {}).get("date-parts") or [[None]])[0][0],
            "journal": (msg.get("container-title") or [""])[0],
            "cited_by_crossref": msg.get("is-referenced-by-count"),
            "title": (msg.get("title") or [""])[0],
        }
    except urllib.error.HTTPError as exc:
        return {"doi": doi, "status": f"http_{exc.code}"}


def fetch_openalex_doi(doi: str) -> dict:
    url = f"https://api.openalex.org/works/https://doi.org/{urllib.parse.quote(doi, safe='')}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        msg = json.loads(resp.read().decode("utf-8"))
    src = (msg.get("primary_location") or {}).get("source") or {}
    return {
        "openalex_id": msg.get("id"),
        "type": msg.get("type"),
        "year": msg.get("publication_year"),
        "journal": src.get("display_name"),
        "cited_by_openalex": msg.get("cited_by_count"),
        "title": msg.get("title"),
    }


def line_source_ug_m3(q_ug_per_m_s: float, u_ms: float, sigma_z_m: float) -> float:
    """Infinite perpendicular ground-level Gaussian line source C = sqrt(2/pi) * Q / (u * sigma_z)."""
    return math.sqrt(2.0 / math.pi) * q_ug_per_m_s / (u_ms * sigma_z_m)


def main() -> None:
    doi = "10.1016/j.apr.2019.11.018"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. DETERMINISTIC TRAFFIC EMISSION & DISPERSION LOOPHOLES ===")
    aadt = 20000.0
    e_car_g_km = 0.25
    e_hdv_g_km = 3.50

    def line_q_ug_m_s(hdv_frac: float) -> float:
        e_mix_g_km = (1.0 - hdv_frac) * e_car_g_km + hdv_frac * e_hdv_g_km
        # (veh/day * g/km) -> ug/(m*s): * 1e6 ug/g / (1000 m/km * 86400 s/day)
        return (aadt * e_mix_g_km * 1000.0) / 86400.0

    q_boulevard = line_q_ug_m_s(0.02)
    q_freight = line_q_ug_m_s(0.20)
    hdv_ratio = q_freight / q_boulevard

    # Dispersion contrast: daily neutral (Class C: u=4.0 m/s, sigma_z=6.0 m)
    # vs morning rush-hour stable inversion (2.2x flow, 1.8x stop-and-go EF, Class F u=1.5 m/s, sigma_z=2.5 m)
    c_daily_mean = line_source_ug_m3(q_boulevard, u_ms=4.0, sigma_z_m=6.0)
    c_rush_stable = line_source_ug_m3(q_boulevard * 2.2 * 1.8, u_ms=1.5, sigma_z_m=2.5)
    peak_vs_daily_ratio = c_rush_stable / c_daily_mean

    print(f"Identical AADT={aadt:.0f}: Q(2% HDV)={q_boulevard:.2f} vs Q(20% HDV)={q_freight:.2f} ug/(m*s) ({hdv_ratio:.4f}x!)")
    print(f"Boulevard NOx: daily neutral={c_daily_mean:.2f} ug/m^3 vs rush-hour Class F={c_rush_stable:.2f} ug/m^3 ({peak_vs_daily_ratio:.2f}x spike!)")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "aadt_veh_day": aadt,
        "q_2pct_hdv_ug_m_s": round(q_boulevard, 4),
        "q_20pct_hdv_ug_m_s": round(q_freight, 4),
        "hdv_emission_ratio": round(hdv_ratio, 4),
        "c_daily_neutral_ug_m3": round(c_daily_mean, 4),
        "c_rush_stable_ug_m3": round(c_rush_stable, 4),
        "peak_vs_daily_ratio": round(peak_vs_daily_ratio, 4),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

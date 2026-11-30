#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20036 (Sustainable digital infra).

1. Queries live Crossref and OpenAlex APIs for the target review article
   (Sustainable Computing: Informatics and Systems 2022,
   DOI 10.1016/j.suscom.2022.100767) to verify exact metadata and citations.
2. Runs deterministic Scope 2 + Scope 3 carbon accounting checks exposing two
   major loopholes in unpinned digital-infrastructure sustainability specs:
   (a) PUE-only / premature-refresh loophole: lowering PUE from 1.50 to 1.10
       on a 300 W server at 50 g CO2e/kWh cuts operational carbon from 197.10
       to 144.54 kg CO2e/yr (-26.67%), YET halving server lifetime (3.0 -> 1.5 yr)
       doubles annualized embodied carbon (1200 kg CO2e -> 400 to 800 kg/yr),
       yielding a net +58.19% INCREASE in total LCA carbon (597.10 -> 944.54 kg/yr).
   (b) Annual-REC vs. 24/7 hourly Carbon-Free Energy (CFE) loophole: matching
       100% annual MWh with daytime solar RECs (8h/day at 50 g/kWh, 16h/day
       fossil at 450 g/kWh) reports 0.0 g/kWh market-based emissions while
       physically emitting 316.67 g CO2e/kWh (84.21% real hourly mismatch!).
"""

from __future__ import annotations

import json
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


def main() -> None:
    doi = "10.1016/j.suscom.2022.100767"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. DETERMINISTIC PUE-VS-EMBODIED & 24/7-CFE CARBON CHECKS ===")
    p_it_kw = 0.300
    hours_yr = 8760.0
    grid_g_kwh = 50.0  # low-carbon grid
    embodied_kg = 1200.0

    # Baseline: PUE=1.50, 3.0-yr lifetime
    op_base_kg_yr = (p_it_kw * 1.50 * hours_yr * grid_g_kwh) / 1000.0
    emb_base_kg_yr = embodied_kg / 3.0
    tot_base_kg_yr = op_base_kg_yr + emb_base_kg_yr

    # Refresh trap: PUE=1.10, 1.5-yr lifetime
    op_ref_kg_yr = (p_it_kw * 1.10 * hours_yr * grid_g_kwh) / 1000.0
    emb_ref_kg_yr = embodied_kg / 1.5
    tot_ref_kg_yr = op_ref_kg_yr + emb_ref_kg_yr

    op_change_pct = 100.0 * (op_ref_kg_yr - op_base_kg_yr) / op_base_kg_yr
    tot_change_pct = 100.0 * (tot_ref_kg_yr - tot_base_kg_yr) / tot_base_kg_yr

    # Annual REC matching vs Hourly 24/7 CFE (flat 24h load, 8h solar=50g, 16h off-solar=450g)
    # Market-based annual REC claims 0.0 g/kWh; physical 24h average = (8*50 + 16*450)/24
    #Wait: if daytime 8h solar has 3x capacity (REC surplus 2x), annual RECs cover 24h MWh while 16h fossil stays 450g!
    phys_avg_g_kwh = (8.0 * 50.0 + 16.0 * 450.0) / 24.0
    cfe_score_pct = 100.0 * (8.0 / 24.0)  # only 33.33% hourly CFE matched (assuming 100% clean during 8h solar)

    print(f"Baseline (PUE=1.50, 3.0yr): op={op_base_kg_yr:.2f}, emb={emb_base_kg_yr:.2f}, total={tot_base_kg_yr:.2f} kg CO2e/yr")
    print(f"Refresh  (PUE=1.10, 1.5yr): op={op_ref_kg_yr:.2f} ({op_change_pct:+.2f}%), emb={emb_ref_kg_yr:.2f}, total={tot_ref_kg_yr:.2f} ({tot_change_pct:+.2f}%!)")
    print(f"Annual-REC claim: 0.0 g/kWh vs physical flat-load emission={phys_avg_g_kwh:.2f} g CO2e/kWh (hourly CFE={cfe_score_pct:.2f}%)")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "op_base_kg_yr": round(op_base_kg_yr, 2),
        "emb_base_kg_yr": round(emb_base_kg_yr, 2),
        "tot_base_kg_yr": round(tot_base_kg_yr, 2),
        "op_refresh_kg_yr": round(op_ref_kg_yr, 2),
        "emb_refresh_kg_yr": round(emb_ref_kg_yr, 2),
        "tot_refresh_kg_yr": round(tot_ref_kg_yr, 2),
        "op_change_pct": round(op_change_pct, 2),
        "total_lca_change_pct": round(tot_change_pct, 2),
        "phys_avg_grid_g_kwh": round(phys_avg_g_kwh, 2),
        "hourly_cfe_pct": round(cfe_score_pct, 2),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20046 (Messinian salinity crisis).

1. Queries live Crossref and OpenAlex APIs for the target review article
   (Roveri et al. 2016, Petroleum Geoscience, DOI 10.1144/petgeo2015-089)
   to verify exact metadata, document type, and citation counts.
2. Runs exact 1D steady-state Fourier thermal-conduction and Airy isostasy
   checks exposing two Mediterranean petroleum-system modeling loopholes:
   (a) Salt-chimney / halite thermal-conductivity loophole: for a pre-Messinian
       source rock beneath 1000 m Plio-Pleistocene shale (k=1.5 W/(m*K)) and
       2000 m Messinian section (q = 60 mW/m^2, seafloor T0 = 13.0 C):
       - Clastic/shale assumption (k=1.5 W/(m*K) throughout): T_base = 133.00 C
         (squarely in peak oil/gas generation window).
       - Real Messinian halite (k_salt = 5.5 W/(m*K)): salt dT drops from 80.0 C
         to 21.82 C, giving T_base = 74.82 C (-58.18 C cooler -> immature!).
   (b) Desiccation drawdown vs. deep-brine isostasy & overburden stress:
       removing 1500 m seawater (rho_w=1030, rho_m=3300 kg/m^3) induces
       468.18 m of Airy mantle rebound and drops hydrostatic water-column
       load by 15.16 MPa.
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
    doi = "10.1144/petgeo2015-089"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. EXACT FOURIER HALITE-COOLING & AIRY-ISOSTASY CHECKS ===")
    q_heat = 0.060       # W/m^2 (60 mW/m^2 basal heat flow)
    t_seafloor = 13.0    # C
    z_plio = 1000.0      # m Plio-Pleistocene overburden
    z_mess = 2000.0      # m Messinian section
    k_shale = 1.5        # W/(m*K)
    k_salt = 5.5         # W/(m*K)

    dt_plio = q_heat * z_plio / k_shale
    dt_mess_shale = q_heat * z_mess / k_shale
    dt_mess_salt = q_heat * z_mess / k_salt

    t_base_shale_only = t_seafloor + dt_plio + dt_mess_shale
    t_base_with_halite = t_seafloor + dt_plio + dt_mess_salt
    temp_overpredict_c = t_base_shale_only - t_base_with_halite

    # Desiccation drawdown Airy isostasy & hydrostatic stress change
    h_drawdown = 1500.0  # m
    rho_w = 1030.0       # kg/m^3
    rho_m = 3300.0       # kg/m^3
    g = 9.81
    airy_rebound_m = h_drawdown * (rho_w / rho_m)
    dp_water_mpa = (rho_w * g * h_drawdown) / 1.0e6

    print(f"Base source T (uniform shale k=1.5): {t_base_shale_only:.2f} C (oil/gas window)")
    print(f"Base source T (2000m halite k=5.5):  {t_base_with_halite:.2f} C (-{temp_overpredict_c:.2f} C cooler -> immature!)")
    print(f"1500 m drawdown: Airy rebound={airy_rebound_m:.2f} m, hydrostatic load drop={dp_water_mpa:.2f} MPa")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "t_base_shale_only_c": round(t_base_shale_only, 4),
        "t_base_with_halite_c": round(t_base_with_halite, 4),
        "halite_cooling_offset_c": round(temp_overpredict_c, 4),
        "airy_rebound_1500m_drawdown_m": round(airy_rebound_m, 4),
        "hydrostatic_load_drop_mpa": round(dp_water_mpa, 4),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

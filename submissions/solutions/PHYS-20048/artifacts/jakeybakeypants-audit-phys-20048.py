#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20048 (P2P energy sharing in mobile networks).

1. Queries live Crossref and OpenAlex APIs for the target survey article
   (Ad Hoc Networks 2019/2020, DOI 10.1016/j.adhoc.2019.102029) to verify
   exact metadata, document type, and citation counts.
2. Runs exact Friis far-field RF and multi-hop inductive WPT efficiency checks
   exposing two critical loopholes in unpinned P2P mobile energy-sharing specs:
   (a) Lossless/ideal P2P transfer vs. far-field RF WPT at 2.4 GHz (G_t=G_r=1.64,
       P_tx=1.0 W): at d=2.0 m, Friis capture is 6.64e-5 W (0.00664%), and with
       10% low-power RF-DC rectifier efficiency only 6.64 uW DC arrives
       (99.9993% energy lost; 1.50e5x penalty vs. ideal lossless transfer!).
   (b) Multi-hop inductive P2P cascade decay: even with 65% near-field Qi
       coupling and 90% Li-ion charge/discharge efficiency (eta_hop = 0.585),
       k = 4 P2P hops retain only 11.71% end-to-end energy (88.29% dissipated).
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


def main() -> None:
    doi = "10.1016/j.adhoc.2019.102029"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. EXACT FRIIS RF & MULTI-HOP INDUCTIVE WPT CHECKS ===")
    c = 2.99792458e8
    f_hz = 2.4e9
    lam = c / f_hz
    g_ant = 1.64  # half-wave dipole (~2.15 dBi)
    eta_rect = 0.10

    rf_cases = {}
    for d_m in [0.5, 2.0]:
        eta_friis = g_ant * g_ant * ((lam / (4.0 * math.pi * d_m)) ** 2)
        eta_dc = eta_friis * eta_rect
        rf_cases[d_m] = {
            "friis_rf_pct": round(100.0 * eta_friis, 6),
            "end_to_end_dc_pct": round(100.0 * eta_dc, 6),
            "loss_factor_vs_ideal": round(1.0 / eta_dc, 2),
        }
        print(f"2.4 GHz RF WPT at d={d_m} m: Friis RF={100*eta_friis:.5f}%, DC(@10% rect)={100*eta_dc:.6f}% ({1.0/eta_dc:.1f}x loss)")

    # Multi-hop near-field inductive + battery round-trip efficiency
    eta_hop = 0.65 * 0.90  # 0.585 per hop
    hops = {k: round(100.0 * (eta_hop ** k), 4) for k in (1, 2, 4)}
    print(f"Inductive+battery P2P (eta_hop={eta_hop:.3f}): 1-hop={hops[1]}%, 2-hop={hops[2]}%, 4-hop={hops[4]}%")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "rf_wpt_cases": rf_cases,
        "inductive_hop_eff": eta_hop,
        "inductive_multihop_retained_pct": hops,
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20052 (Organic SCLC films).

1. Queries live Crossref and OpenAlex APIs for the target review article
   (Thin Solid Films 2007/2008, DOI 10.1016/j.tsf.2007.11.070) to verify exact
   metadata, document type, and citation counts.
2. Runs exact Mott-Gurney vs. Mark-Helfrich SCLC and V_bi-omission checks
   exposing two organic-film mobility extraction loopholes:
   (a) Mark-Helfrich exponential-trap scaling (T_c = 900 K, T = 300 K ->
       l = T_c/T = 3.0, J ~ V^(l+1) / L^(2l+1) = V^4 / L^7) vs. trap-free
       Mott-Gurney (J ~ V^2 / L^3):
       - Over a 5x voltage span (1 V -> 5 V), blind Mott-Gurney apparent
         mobility drifts by 25.0x!
       - Over a 3x thickness step (100 nm -> 300 nm), Mark-Helfrich current
         drops 2187x vs. Mott-Gurney's 27x (an 81.0x scaling discrepancy!).
   (b) Built-in voltage V_bi omission: for V_bi = 1.2 V (e.g. PEDOT:PSS/Al)
       at applied V = 2.0 V, omitting V_bi replaces (V - V_bi)^2 = 0.64 V^2
       with V^2 = 4.0 V^2, underestimating extracted mobility mu by 6.25x!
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
    doi = "10.1016/j.tsf.2007.11.070"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. EXACT MOTT-GURNEY VS. MARK-HELFRICH & V_BI CHECKS ===")
    # Exponential trap parameter l = T_c / T = 900 / 300 = 3.0
    ell = 900.0 / 300.0
    v_ratio = 5.0
    l_ratio = 3.0

    # Blind Mott-Gurney apparent mobility drift with voltage: (V2/V1)^(ell - 1)
    mu_app_v_drift = v_ratio ** (ell - 1.0)
    # Thickness scaling: Mott-Gurney (L2/L1)^3 vs Mark-Helfrich (L2/L1)^(2*ell + 1)
    mg_l_drop = l_ratio ** 3
    mh_l_drop = l_ratio ** (2.0 * ell + 1.0)
    thickness_discrepancy = mh_l_drop / mg_l_drop

    # Built-in voltage V_bi omission at V = 2.0 V, V_bi = 1.2 V
    v_app = 2.0
    v_bi = 1.2
    vbi_mu_underest = (v_app ** 2) / ((v_app - v_bi) ** 2)

    # Exact Mott-Gurney current density J_MG at L=100 nm, eps_r=3.5, mu=1e-3 cm^2/(V*s)=1e-7 m^2/(V*s), V_eff=5 V
    eps0 = 8.854187817e-12
    eps_r = 3.5
    mu_si = 1.0e-7
    l_m = 100.0e-9
    j_mg_a_m2 = (9.0 / 8.0) * eps0 * eps_r * mu_si * (5.0 ** 2) / (l_m ** 3)
    j_mg_ma_cm2 = j_mg_a_m2 * 0.1  # 1 A/m^2 = 0.1 mA/cm^2

    print(f"Exponential traps (l={ell:.1f}): 1->5 V apparent MG mobility drift={mu_app_v_drift:.1f}x")
    print(f"Thickness 100->300 nm: MG drop={mg_l_drop:.0f}x vs MH drop={mh_l_drop:.0f}x ({thickness_discrepancy:.1f}x discrepancy!)")
    print(f"Omitting V_bi={v_bi} V at V={v_app} V underestimates mobility by {vbi_mu_underest:.2f}x")
    print(f"Trap-free Mott-Gurney J(5 V, 100 nm) = {j_mg_ma_cm2:.3f} mA/cm^2")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "trap_ell": ell,
        "apparent_mu_voltage_drift_1_to_5v": mu_app_v_drift,
        "mg_thickness_drop_3x": mg_l_drop,
        "mh_thickness_drop_3x": mh_l_drop,
        "thickness_scaling_discrepancy": thickness_discrepancy,
        "vbi_omission_mu_underestimate": round(vbi_mu_underest, 4),
        "j_mg_5v_100nm_ma_cm2": round(j_mg_ma_cm2, 4),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

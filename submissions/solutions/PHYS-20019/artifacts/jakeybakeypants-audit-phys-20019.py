#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20019 (Electrical machine RDO).

1. Queries live Crossref and OpenAlex APIs for the target review article
   (DOI 10.3390/app10196653, Applied Sciences 2020) to verify exact metadata,
   document type, and citation counts.
2. Runs two deterministic Robust Design Optimization (RDO) loophole checks:
   (a) Knife-edge DDO vs. RDO tolerance loophole (slot/magnet geometric
       tolerance sigma_x = 0.05 mm, 3-sigma worst case +/- 0.15 mm):
       - DDO knife-edge optimum f_ddo(dx) = 1.0 + 1600*dx^2 achieves nominal
         1.0% ripple, yet E[f_ddo] = 5.0% and +/-3-sigma worst-case explodes
         37.0x to 37.0%.
       - Robust plateau f_rdo(dx) = 2.2 + 25*dx^2 has nominal 2.2%, E[f_rdo] =
         2.2625%, and +/-3-sigma worst-case 2.7625% (13.39x lower worst-case!).
   (b) Thermal demagnetization loophole for NdFeB (N38SH) magnets from
       T_ref = 20 C to T_hot = 150 C (dT = 130 K; alpha_Br = -0.0012 /K,
       beta_Hcj = -0.0055 /K): remanence drops 15.6% while intrinsic coercivity
       H_cj collapses by 71.5% (leaving only 28.5% margin against peak
       demagnetizing d-axis current!).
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
    doi = "10.3390/app10196653"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. DETERMINISTIC RDO TOLERANCE & THERMAL DEMAGNETIZATION CHECKS ===")
    sigma_x = 0.05  # mm manufacturing tolerance
    worst_dx = 3.0 * sigma_x  # 0.15 mm (3-sigma)

    # Local quadratic sensitivity models: f(dx) = f0 + c * dx^2
    # Since E[dx^2] = sigma_x^2 and Var[dx^2] = 2 * sigma_x^4 for Gaussian dx:
    f0_ddo, c_ddo = 1.0, 1600.0
    f0_rdo, c_rdo = 2.2, 25.0

    mean_ddo = f0_ddo + c_ddo * (sigma_x ** 2)
    wc3_ddo = f0_ddo + c_ddo * (worst_dx ** 2)
    mean_rdo = f0_rdo + c_rdo * (sigma_x ** 2)
    wc3_rdo = f0_rdo + c_rdo * (worst_dx ** 2)
    wc3_ratio = wc3_ddo / wc3_rdo

    # NdFeB N38SH thermal derating from 20 C to 150 C (dT = 130 K)
    dt_k = 150.0 - 20.0
    alpha_br = -0.0012   # /K
    beta_hcj = -0.0055   # /K
    br_retained_pct = 100.0 * (1.0 + alpha_br * dt_k)
    hcj_retained_pct = 100.0 * (1.0 + beta_hcj * dt_k)
    hcj_loss_pct = 100.0 - hcj_retained_pct

    print(f"DDO knife-edge: nominal={f0_ddo:.2f}%, E[f]={mean_ddo:.4f}%, 3-sigma worst={wc3_ddo:.4f}%")
    print(f"RDO plateau:    nominal={f0_rdo:.2f}%, E[f]={mean_rdo:.4f}%, 3-sigma worst={wc3_rdo:.4f}% ({wc3_ratio:.2f}x better!)")
    print(f"NdFeB 20C->150C: Br retained={br_retained_pct:.1f}%, Hcj retained={hcj_retained_pct:.1f}% (-{hcj_loss_pct:.1f}% coercivity collapse!)")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "sigma_x_mm": sigma_x,
        "ddo_nominal_pct": f0_ddo,
        "ddo_expected_pct": round(mean_ddo, 4),
        "ddo_3sigma_worst_pct": round(wc3_ddo, 4),
        "rdo_nominal_pct": f0_rdo,
        "rdo_expected_pct": round(mean_rdo, 4),
        "rdo_3sigma_worst_pct": round(wc3_rdo, 4),
        "wc3_improvement_ratio": round(wc3_ratio, 4),
        "ndfeb_dt_k": dt_k,
        "ndfeb_br_retained_pct": round(br_retained_pct, 2),
        "ndfeb_hcj_retained_pct": round(hcj_retained_pct, 2),
        "ndfeb_hcj_loss_pct": round(hcj_loss_pct, 2),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

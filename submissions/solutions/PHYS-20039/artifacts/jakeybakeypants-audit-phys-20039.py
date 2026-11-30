#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20039 (Polyelectrolyte nanocarriers).

1. Queries live Crossref and OpenAlex APIs for the target review article
   (Current Opinion in Colloid & Interface Science 2014,
   DOI 10.1016/j.cocis.2014.03.014) to verify exact metadata and citations.
2. Runs exact Debye-Huckel, Henderson-Hasselbalch, and Rayleigh-DLS checks
   exposing three loopholes in unpinned polyelectrolyte nanocarrier specs:
   (a) DI-water vs. physiological-PBS Debye screening: kappa^-1 = 0.304/sqrt(I) nm
       contracts 12.25x from 9.613 nm (1 mM DI water) to 0.785 nm (150 mM PBS).
   (b) Synthesis-pH (5.0) vs. blood-pH (7.4) amine protonation (chitosan pKa=6.3):
       protonation fraction drops 12.94x from 95.23% to 7.36%, dissolving
       unmodified ionic crosslinks.
   (c) DLS number-mean vs. intensity-mean hiding of aggregation: 1% by number
       of 500 nm aggregates mixed with 99% of 80 nm particles leaves D_num=84.2 nm
       while contributing 99.83% of Rayleigh I ~ d^6 scattering (D_int=499.3 nm,
       a 5.93x size discrepancy!).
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
    doi = "10.1016/j.cocis.2014.03.014"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. EXACT DEBYE SCREENING, PH PROTONATION & DLS SCATTERING CHECKS ===")
    # (a) Debye length kappa^-1 = 0.304 / sqrt(I_M) nm at 25 C in water
    debye_1mm = 0.304 / math.sqrt(0.001)
    debye_150mm = 0.304 / math.sqrt(0.150)
    debye_ratio = debye_1mm / debye_150mm

    # (b) Chitosan amine protonation alpha = 1 / (1 + 10^(pH - pKa)), pKa = 6.3
    pka = 6.3
    alpha_ph50 = 1.0 / (1.0 + 10.0 ** (5.0 - pka))
    alpha_ph74 = 1.0 / (1.0 + 10.0 ** (7.4 - pka))
    proton_ratio = alpha_ph50 / alpha_ph74

    # (c) Rayleigh DLS scattering I ~ d^6: 99% at 80 nm + 1% at 500 nm
    n1, d1 = 0.99, 80.0
    n2, d2 = 0.01, 500.0
    d_num = n1 * d1 + n2 * d2
    i1 = n1 * (d1 ** 6)
    i2 = n2 * (d2 ** 6)
    agg_intensity_share_pct = 100.0 * i2 / (i1 + i2)
    d_int = (i1 * d1 + i2 * d2) / (i1 + i2)
    dls_ratio = d_int / d_num

    print(f"Debye length: 1 mM DI={debye_1mm:.3f} nm vs 150 mM PBS={debye_150mm:.3f} nm ({debye_ratio:.2f}x contraction!)")
    print(f"Chitosan protonation (pKa=6.3): pH 5.0={100*alpha_ph50:.2f}% vs pH 7.4={100*alpha_ph74:.2f}% ({proton_ratio:.2f}x drop!)")
    print(f"DLS (99% 80nm + 1% 500nm): D_num={d_num:.2f} nm vs D_int={d_int:.2f} nm ({dls_ratio:.2f}x; aggregates={agg_intensity_share_pct:.2f}% of I)")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "debye_1mm_nm": round(debye_1mm, 4),
        "debye_150mm_nm": round(debye_150mm, 4),
        "debye_contraction_ratio": round(debye_ratio, 4),
        "chitosan_protonation_ph50_pct": round(100.0 * alpha_ph50, 4),
        "chitosan_protonation_ph74_pct": round(100.0 * alpha_ph74, 4),
        "protonation_drop_ratio": round(proton_ratio, 4),
        "dls_number_mean_nm": round(d_num, 4),
        "dls_intensity_mean_nm": round(d_int, 4),
        "dls_int_over_num_ratio": round(dls_ratio, 4),
        "aggregate_scattering_share_pct": round(agg_intensity_share_pct, 4),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

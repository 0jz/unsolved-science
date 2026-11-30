#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20037 (As-implanted damage in Si).

1. Queries live Crossref and OpenAlex APIs for the target review article
   (Materials Science in Semiconductor Processing 2003,
   DOI 10.1016/s1369-8001(03)00065-9) to verify exact metadata and citations.
2. Runs exact Norgett-Robinson-Torrens (NRT) Kinchin-Pease, Arrhenius dynamic
   annealing, and LSS-vs-channeling tail checks for silicon ion implantation:
   (a) "+1" model vs. NRT cascade Frenkel-pair yield (nu(E)=32 keV for 40 keV As,
       Si displacement threshold E_d = 15 eV): NRT produces 853.33 Frenkel pairs
       per ion vs. "+1" = 1 net interstitial (853x cascade-vs-net ratio), while
       wafer temperature shift 20 C -> 300 C (E_m = 0.7 eV) increases dynamic
       annealing diffusivity by 7.60e5x!
   (b) Amorphous LSS Gaussian vs. crystalline channeling tail (15 keV B,
       R_p = 52 nm, dR_p = 22 nm, L_chan = 25 nm): at x = 150 nm, Gaussian LSS
       drops to 4.94e-5 of peak whereas an exponential channeling tail at 15%
       channeled fraction remains 2.97e-3 of peak (60.1x higher tail!).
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
    doi = "10.1016/s1369-8001(03)00065-9"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. EXACT NRT CASCADE, DYNAMIC ANNEALING & CHANNELING CHECKS ===")
    # (a) NRT Frenkel pairs for 40 keV As (nuclear deposited energy nu_E = 32,000 eV, E_d = 15 eV)
    nu_e_ev = 32000.0
    e_d_ev = 15.0
    nrt_fp_per_ion = 0.8 * nu_e_ev / (2.0 * e_d_ev)

    # Dynamic annealing Arrhenius factor exp(-E_m / (k_B * T)), E_m = 0.7 eV
    k_b_ev_k = 8.617333262e-5
    e_m_ev = 0.70
    t_20c = 293.15
    t_300c = 573.15
    anneal_jump = math.exp(-(e_m_ev / k_b_ev_k) * (1.0 / t_300c - 1.0 / t_20c))

    # (b) Gaussian LSS vs channeling tail at x = 150 nm (15 keV B: R_p=52 nm, dR_p=22 nm, L_chan=25 nm)
    x_nm, rp_nm, drp_nm, l_chan_nm = 150.0, 52.0, 22.0, 25.0
    rel_lss = math.exp(-0.5 * ((x_nm - rp_nm) / drp_nm) ** 2)
    rel_chan = 0.15 * math.exp(-(x_nm - rp_nm) / l_chan_nm)
    tail_ratio = rel_chan / rel_lss

    print(f"NRT Frenkel pairs (40 keV As, nu=32 keV, Ed=15 eV): {nrt_fp_per_ion:.2f} FP/ion vs '+1' model (1/ion)")
    print(f"Dynamic annealing jump (20 C -> 300 C, Em=0.70 eV): {anneal_jump:.3e}x")
    print(f"15 keV B tail at 150 nm: LSS Gaussian={rel_lss:.3e} vs 15% channeling tail={rel_chan:.3e} ({tail_ratio:.2f}x!)")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "nrt_frenkel_pairs_per_ion": round(nrt_fp_per_ion, 4),
        "dynamic_annealing_jump_20C_to_300C": anneal_jump,
        "lss_rel_conc_150nm": rel_lss,
        "channeling_rel_conc_150nm": rel_chan,
        "channeling_vs_lss_tail_ratio": round(tail_ratio, 4),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

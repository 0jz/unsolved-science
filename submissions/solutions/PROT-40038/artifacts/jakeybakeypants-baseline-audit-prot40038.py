#!/usr/bin/env python3
"""
Baseline physical-energetics & structural-resolution audit for PROT-40038:
"Secondary Forces in Protein Folding" (Newberry & Raines, ACS Chem. Biol.
14(8):1677-1686, 2019, doi:10.1021/acschembio.9b00339).

Zero-dependency Python 3.12 script that:
  1. Queries live Crossref REST API metadata for:
       - Newberry & Raines (2019, ACS Chem. Biol., 10.1021/acschembio.9b00339)
       - Tsuboyama et al. (2023, Nature, 10.1038/s41586-023-06328-6):
         Mega-scale experimental folding stability (Delta-G / Delta-Delta-G)
       - Pak et al. (2023, PLoS ONE, 10.1371/journal.pone.0282689): AlphaFold
         failure to predict single-mutation Delta-Delta-G stability changes
  2. Queries live RCSB PDB Search API v2 to quantify the scarcity of
     sub-atomic resolution (<= 1.2 A, required to resolve n->pi* carbonyl
     pyramidalization & H-bond geometry) and neutron-diffraction structures
     (direct H-atom positions) across all protein PDB entries.
  3. Computes exact Boltzmann two-state folding thermodynamics at T=298.15 K
     showing that a 1.5 kcal/mol secondary-force error shifts K_fold by
     12.57x and flips a 90%-folded protein (Delta-G = -1.30 kcal/mol) to
     majority-unfolded (41.6% folded at +0.20 kcal/mol) without altering
     static backbone RMSD.

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/PROT-40038/artifacts/jakeybakeypants-baseline-audit-prot40038.py

Writes jakeybakeypants-baseline-audit-prot40038-results.json alongside this script.
Exits 0 only if Crossref and RCSB PDB Search API v2 both resolve live.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import urllib.request

USER_AGENT = "unsolved-science-prot40038-spec-audit/1.0"
R_KCAL_MOL_K = 0.00198720425864083
T_KELVIN = 298.15
RT_298 = R_KCAL_MOL_K * T_KELVIN  # 0.59248 kcal/mol

DOIS = [
    ("Newberry_Raines_2019_ACSChemBiol", "10.1021/acschembio.9b00339"),
    ("Tsuboyama_2023_Nature_MegaScale_ddG", "10.1038/s41586-023-06328-6"),
    ("Pak_2023_PLoSONE_AF2_ddG_Failure", "10.1371/journal.pone.0282689"),
]


def http_get_json(url: str) -> dict | list:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def rcsb_count(query_obj: dict) -> int:
    body = {"query": query_obj, "return_type": "entry", "request_options": {"return_counts": True}}
    req = urllib.request.Request(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        data=json.dumps(body).encode("utf-8"),
        headers={"Content-Type": "application/json", "User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return int(json.load(resp)["total_count"])


def fetch_crossref(doi: str) -> dict:
    msg = http_get_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = msg.get("published") or msg.get("issued") or {}
    year = (pub.get("date-parts") or [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": (msg.get("title") or [""])[0],
        "year": year,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def folded_fraction(dg_kcal_mol: float) -> float:
    k_fold = math.exp(-dg_kcal_mol / RT_298)
    return k_fold / (1.0 + k_fold)


def main() -> int:
    print("PROT-40038 Live Crossref / RCSB PDB v2 + Boltzmann Energetics Audit")
    print("=" * 90)

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:30s} ({v['year']}, cites={v['citation_count_crossref']:4d}): {v['title'][:46]}")

    print("-" * 90)
    q_prot = {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater", "value": 0}}
    q_subatomic = {"type": "group", "logical_operator": "and", "nodes": [
        q_prot,
        {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.resolution_combined", "operator": "less_or_equal", "value": 1.2}},
    ]}
    q_neutron = {"type": "group", "logical_operator": "and", "nodes": [
        q_prot,
        {"type": "terminal", "service": "text", "parameters": {"attribute": "exptl.method", "operator": "exact_match", "value": "NEUTRON DIFFRACTION"}},
    ]}

    n_prot = rcsb_count(q_prot)
    n_sub = rcsb_count(q_subatomic)
    n_neu = rcsb_count(q_neutron)
    print(f"RCSB PDB all protein entries            : {n_prot:7d}")
    print(f"RCSB PDB sub-atomic (<= 1.2 A) entries  : {n_sub:7d} ({100.0*n_sub/n_prot:.2f}%)")
    print(f"RCSB PDB neutron diffraction entries    : {n_neu:7d} ({100.0*n_neu/n_prot:.3f}%)")

    # Exact Boltzmann two-state folding sensitivity to secondary-force ddG error
    dg_native = -1.30  # ~90% folded small domain at 298.15 K
    ddg_error = 1.50   # Typical 1.5 kcal/mol secondary-force omission (e.g. n->pi* / cation-pi)
    f_native = folded_fraction(dg_native)
    f_perturbed = folded_fraction(dg_native + ddg_error)
    k_ratio = math.exp(ddg_error / RT_298)

    thermo = {
        "temperature_K": T_KELVIN,
        "RT_kcal_per_mol": round(RT_298, 5),
        "native_dg_kcal_per_mol": dg_native,
        "native_folded_fraction_pct": round(100.0 * f_native, 2),
        "secondary_force_ddg_error_kcal_per_mol": ddg_error,
        "perturbed_dg_kcal_per_mol": round(dg_native + ddg_error, 2),
        "perturbed_folded_fraction_pct": round(100.0 * f_perturbed, 2),
        "kfold_equilibrium_shift_factor": round(k_ratio, 2),
    }

    print("-" * 90)
    print(
        f"Boltzmann sensitivity (298.15 K): a +{ddg_error:.2f} kcal/mol secondary-force error shifts "
        f"K_fold by {thermo['kfold_equilibrium_shift_factor']}x and drops folded population from "
        f"{thermo['native_folded_fraction_pct']}% to {thermo['perturbed_folded_fraction_pct']}%!"
    )

    summary = {
        "rcsb_all_protein_entries": n_prot,
        "rcsb_subatomic_le_1p2A_entries": n_sub,
        "rcsb_subatomic_pct_of_pdb": round(100.0 * n_sub / n_prot, 2),
        "rcsb_neutron_diffraction_entries": n_neu,
        "rcsb_neutron_pct_of_pdb": round(100.0 * n_neu / n_prot, 3),
        "kfold_shift_per_1p5_kcal_error": thermo["kfold_equilibrium_shift_factor"],
        "folded_pct_drop_native_to_perturbed": [
            thermo["native_folded_fraction_pct"],
            thermo["perturbed_folded_fraction_pct"],
        ],
        "static_casp_rmsd_measures_ddg": False,
    }

    report = {
        "problem_id": "PROT-40038",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_literature_baseline": lit,
        "rcsb_pdb_resolution_baseline": {
            "all_protein_entries": n_prot,
            "subatomic_le_1p2A_entries": n_sub,
            "neutron_diffraction_entries": n_neu,
        },
        "boltzmann_thermodynamics_baseline": thermo,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40038-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (n_prot > 200000 and len(lit) == len(DOIS)) else 1


if __name__ == "__main__":
    raise SystemExit(main())

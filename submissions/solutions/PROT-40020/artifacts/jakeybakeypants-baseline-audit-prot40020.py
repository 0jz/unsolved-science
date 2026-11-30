#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for PROT-40020:
"High-accuracy protein structure prediction in CASP14"
Source paper: Pereira et al., Proteins 89(12):1687-1699 (2021), doi:10.1002/prot.26171.

Queries live Crossref and RCSB PDB Search v2 APIs (Python 3.12 stdlib only):
  1. Crossref REST API: live metadata for Pereira et al. (2021, PROT-40020) alongside
     sibling catalog duplicates Jumper et al. (2021, PROT-40001) and Kryshtafovych et al.
     (2021, PROT-40011), documenting exact 3-way CASP14 catalog overlap.
  2. RCSB PDB Search v2 API: live counts of pre-2022 leaked CASP14-era entries vs.
     post-2024-01-01 blind prospective atomic-accuracy pools:
       - Ultra-high-resolution (<= 2.0 A) protein-ligand entries (for all-atom side-chain
         & holo-pocket geometry evaluation)
       - Multi-chain oligomeric assemblies (for stoichiometry-unknown multimer prediction)
       - Solution NMR & cryo-EM entries (for conformational dynamics beyond crystal packing)

Run:
  python3 submissions/solutions/PROT-40020/artifacts/jakeybakeypants-baseline-audit-prot40020.py

Writes jakeybakeypants-baseline-audit-prot40020-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-prot40020-spec-audit/1.0"

CROSSREF_DOIS = [
    ("Pereira et al. CASP14 High-Accuracy (PROT-40020)", "10.1002/prot.26171"),
    ("Jumper et al. AlphaFold2 (PROT-40001)", "10.1038/s41586-021-03819-2"),
    ("Kryshtafovych et al. CASP14 (PROT-40011)", "10.1002/prot.26237"),
]


def fetch_json(url: str) -> Any:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": (msg.get("container-title") or [""])[0],
        "title": (msg.get("title") or [""])[0],
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def rcsb_count(query_obj: dict[str, Any]) -> int:
    payload = {"query": query_obj, "return_type": "entry", "request_options": {"return_counts": True}}
    req = urllib.request.Request(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        data=json.dumps(payload).encode("utf-8"),
        headers={"User-Agent": USER_AGENT, "Accept": "application/json", "Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        raw = resp.read().decode("utf-8").strip()
        return int(json.loads(raw).get("total_count", 0)) if raw else 0


def main() -> int:
    print("=" * 84)
    print("PROT-40020 SPEC AUDIT · CASP14 DUPLICATION & POST-2024 ATOMIC-ACCURACY BASELINE")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:50s} | {m['year']} | cites={m['is_referenced_by_count']:5d}")

    q_pre2022 = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "rcsb_accession_info.initial_release_date",
            "operator": "less",
            "value": "2022-01-01T00:00:00Z",
        },
    }
    q_post2024 = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "rcsb_accession_info.initial_release_date",
            "operator": "greater_or_equal",
            "value": "2024-01-01T00:00:00Z",
        },
    }
    q_post2024_le2a_lig = {
        "type": "group",
        "logical_operator": "and",
        "nodes": [
            q_post2024,
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater", "value": 0}},
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.nonpolymer_entity_count", "operator": "greater", "value": 0}},
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.resolution_combined", "operator": "less_or_equal", "value": 2.0}},
        ],
    }
    q_post2024_oligomers = {
        "type": "group",
        "logical_operator": "and",
        "nodes": [
            q_post2024,
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater", "value": 0}},
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.deposited_polymer_entity_instance_count", "operator": "greater_or_equal", "value": 2}},
        ],
    }
    q_post2024_em_nmr = {
        "type": "group",
        "logical_operator": "and",
        "nodes": [
            q_post2024,
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater", "value": 0}},
            {
                "type": "group",
                "logical_operator": "or",
                "nodes": [
                    {"type": "terminal", "service": "text", "parameters": {"attribute": "exptl.method", "operator": "exact_match", "value": "ELECTRON MICROSCOPY"}},
                    {"type": "terminal", "service": "text", "parameters": {"attribute": "exptl.method", "operator": "exact_match", "value": "SOLUTION NMR"}},
                ],
            },
        ],
    }

    n_pre2022 = rcsb_count(q_pre2022)
    n_post2024_le2a_lig = rcsb_count(q_post2024_le2a_lig)
    n_post2024_olig = rcsb_count(q_post2024_oligomers)
    n_post2024_em_nmr = rcsb_count(q_post2024_em_nmr)

    pdb_stats = {
        "pre_2022_casp14_era_leaked_entries": n_pre2022,
        "post_2024_le_2p0a_protein_ligand_entries": n_post2024_le2a_lig,
        "post_2024_oligomeric_multichain_entries": n_post2024_olig,
        "post_2024_cryoem_and_nmr_entries": n_post2024_em_nmr,
    }

    print("-" * 84)
    print(f"RCSB PDB pre-2022 (leaked CASP14 era):             {n_pre2022:7,d} entries")
    print(f"RCSB PDB post-2024 <=2.0A protein-ligand (atomic): {n_post2024_le2a_lig:7,d} entries")
    print(f"RCSB PDB post-2024 oligomeric (>=2 chains):        {n_post2024_olig:7,d} entries")
    print(f"RCSB PDB post-2024 cryo-EM + Solution NMR:         {n_post2024_em_nmr:7,d} entries")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "PROT-40020",
        "catalog_duplicate_siblings": ["PROT-40001", "PROT-40011"],
        "crossref_literature": lit,
        "rcsb_atomic_frontier_counts": pdb_stats,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40020-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(lit) == len(CROSSREF_DOIS) and n_post2024_le2a_lig > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())

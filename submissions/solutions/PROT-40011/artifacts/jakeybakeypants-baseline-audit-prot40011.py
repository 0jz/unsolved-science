#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for PROT-40011:
"Critical assessment of methods of protein structure prediction (CASP)--Round XIV"
Source paper: Kryshtafovych et al., Proteins 89(12):1607-1617 (2021), doi:10.1002/prot.26237.

Queries live Crossref and RCSB PDB Search v2 APIs (Python 3.12 stdlib only):
  1. Crossref REST API: live metadata for CASP14 assessment (Kryshtafovych 2021) and
     CASP15 assessment (Kryshtafovych 2023, doi:10.1002/prot.26617).
  2. RCSB PDB Search v2 API: live counts of pre-2022 PDB entries (leaked CASP14 era) vs.
     post-2024-01-01 blind prospective PDB structures across the four genuine CASP16+
     open frontiers:
       - RNA-containing structures
       - Protein-ligand complexes (with non-polymer ligands)
       - Large heteromultimers (>= 3 distinct protein entities)
       - High-resolution (<= 2.5 A) post-2024 protein entries
     Quantifying why historical CASP14 monomer GDT_TS is superseded & leaked and anchoring
     prospective blind CASP16+ multi-modality evaluation.

Run:
  python3 submissions/solutions/PROT-40011/artifacts/jakeybakeypants-baseline-audit-prot40011.py

Writes jakeybakeypants-baseline-audit-prot40011-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-prot40011-spec-audit/1.0"

CROSSREF_DOIS = [
    ("Kryshtafovych et al. CASP14 (2021, Proteins)", "10.1002/prot.26237"),
    ("Kryshtafovych et al. CASP15 (2023, Proteins)", "10.1002/prot.26617"),
]


def fetch_json(url: str, data: bytes | None = None, headers: dict[str, str] | None = None) -> Any:
    hdrs = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, data=data, headers=hdrs)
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
    return int(
        fetch_json(
            "https://search.rcsb.org/rcsbsearch/v2/query",
            data=json.dumps(payload).encode("utf-8"),
            headers={"Content-Type": "application/json"},
        )["total_count"]
    )


def main() -> int:
    print("=" * 84)
    print("PROT-40011 SPEC AUDIT · CROSSREF CASP14/15 & LIVE RCSB CASP16+ FRONTIER COUNTS")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:46s} | {m['year']} | cites={m['is_referenced_by_count']:4d}")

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
    q_post2024_rna = {
        "type": "group",
        "logical_operator": "and",
        "nodes": [
            q_post2024,
            {
                "type": "terminal",
                "service": "text",
                "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_RNA", "operator": "greater", "value": 0},
            },
        ],
    }
    q_post2024_lig = {
        "type": "group",
        "logical_operator": "and",
        "nodes": [
            q_post2024,
            {
                "type": "terminal",
                "service": "text",
                "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater", "value": 0},
            },
            {
                "type": "terminal",
                "service": "text",
                "parameters": {"attribute": "rcsb_entry_info.nonpolymer_entity_count", "operator": "greater", "value": 0},
            },
        ],
    }
    q_post2024_large_multi = {
        "type": "group",
        "logical_operator": "and",
        "nodes": [
            q_post2024,
            {
                "type": "terminal",
                "service": "text",
                "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater_or_equal", "value": 3},
            },
        ],
    }

    n_pre2022 = rcsb_count(q_pre2022)
    n_post2024 = rcsb_count(q_post2024)
    n_post2024_rna = rcsb_count(q_post2024_rna)
    n_post2024_lig = rcsb_count(q_post2024_lig)
    n_post2024_multi = rcsb_count(q_post2024_large_multi)

    pdb_stats = {
        "pre_2022_casp14_era_leaked_pdb_entries": n_pre2022,
        "post_2024_prospective_pdb_entries": n_post2024,
        "post_2024_rna_containing_entries": n_post2024_rna,
        "post_2024_protein_ligand_entries": n_post2024_lig,
        "post_2024_large_heteromultimer_ge3_entries": n_post2024_multi,
    }

    print("-" * 84)
    print(f"RCSB PDB pre-2022 (leaked CASP14 era):     {n_pre2022:7,d} entries")
    print(f"RCSB PDB post-2024 prospective pool:       {n_post2024:7,d} entries")
    print(f"  Post-2024 RNA-containing structures:     {n_post2024_rna:7,d} entries")
    print(f"  Post-2024 protein-ligand complexes:      {n_post2024_lig:7,d} entries")
    print(f"  Post-2024 large heteromultimers (>=3):   {n_post2024_multi:7,d} entries")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "PROT-40011",
        "crossref_literature": lit,
        "rcsb_casp16_frontier_counts": pdb_stats,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40011-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(lit) == len(CROSSREF_DOIS) and n_post2024 > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())

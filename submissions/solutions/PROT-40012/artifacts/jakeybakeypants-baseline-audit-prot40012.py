#!/usr/bin/env python3
"""
Baseline CASP-benchmark & PDB temporal-leakage audit for PROT-40012
("Critical assessment of methods of protein structure prediction (CASP)
- Round XIII", Kryshtafovych et al., Proteins 87(12):1011-1020, 2019,
doi:10.1002/prot.25823).

Overlapping historical CASP-round catalog entries in life-sciences.json:
  - PROT-40012: CASP Round XIII (2019)
  - PROT-40011: CASP Round XIV (2021)
  - PROT-40049: CASP Round XV (2023)

Why this baseline audit is needed:
  The catalog entry cites a 2019 overview of the 2018 CASP13 competition
  with a generic criterion ("Reproducible structural accuracy or ensemble
  benchmark (RMSD/lDDT/NMR) outperforming baseline on blind PDB/CASP split")
  and no implemented verifier (`verifiers/pending/prot-40012` does not
  exist). Because all CASP13 (2018) targets are long-published in PDB and
  embedded in modern folding-model training sets (AlphaFold2/3, ESMFold,
  RoseTTAFold, Boltz, Chai-1), evaluating on CASP13 is completely leaked
  and superseded on monomers.

This zero-dependency (Python 3.12 stdlib only) script queries two live
public APIs:
  1. Crossref REST API for CASP13 (doi:10.1002/prot.25823).
  2. RCSB PDB Search API v2 to quantify:
     (a) PDB growth since CASP13 (pre-2018-05-01 vs. live total);
     (b) The post-2024-05-01 prospective blind target pool across the
         four genuinely open post-AF2 CASP categories: heteromeric
         multimers, protein-ligand complexes, RNA-containing structures,
         and overall post-2024 protein entries.

Run:
  python3 jakeybakeypants-baseline-audit-prot40012.py

Writes jakeybakeypants-baseline-results-prot40012.json next to this script.
Exits 0 only if Crossref and all RCSB PDB Search v2 queries succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request

SOURCE_DOI = "10.1002/prot.25823"

HEADERS = {
    "User-Agent": "unsolved-science-prot40012-audit/1.0",
    "Content-Type": "application/json",
    "Accept": "application/json",
}


def fetch_crossref(doi: str) -> dict:
    req = urllib.request.Request(f"https://api.crossref.org/works/{doi}", headers=HEADERS)
    with urllib.request.urlopen(req, timeout=20) as resp:
        m = json.loads(resp.read().decode("utf-8"))["message"]
    return {
        "doi": doi,
        "title": (m.get("title") or [""])[0],
        "authors": [a.get("family", "") for a in m.get("author", [])[:6]],
        "journal": (m.get("container-title") or [""])[0],
        "year": m.get("published", {}).get("date-parts", [[None]])[0][0],
        "cited_by_count_crossref": int(m.get("is-referenced-by-count", 0)),
    }


def rcsb_count(nodes: list[dict]) -> int:
    query = {"type": "group", "logical_operator": "and", "nodes": nodes}
    req = urllib.request.Request(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        data=json.dumps(
            {"query": query, "return_type": "entry", "request_options": {"return_counts": True}}
        ).encode("utf-8"),
        headers=HEADERS,
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        return int(json.loads(resp.read().decode("utf-8"))["total_count"])


def term(attr: str, op: str, val) -> dict:
    return {"type": "terminal", "service": "text", "parameters": {"attribute": attr, "operator": op, "value": val}}


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    pdb_pre_casp13 = rcsb_count([
        term("rcsb_entry_info.polymer_entity_count_protein", "greater", 0),
        term("rcsb_accession_info.initial_release_date", "less", "2018-05-01T00:00:00Z"),
    ])
    pdb_total = rcsb_count([
        term("rcsb_entry_info.polymer_entity_count_protein", "greater", 0),
    ])
    post24_all_prot = rcsb_count([
        term("rcsb_entry_info.polymer_entity_count_protein", "greater", 0),
        term("rcsb_accession_info.initial_release_date", "greater_or_equal", "2024-05-01T00:00:00Z"),
    ])
    post24_heteromers = rcsb_count([
        term("rcsb_entry_info.polymer_entity_count_protein", "greater_or_equal", 2),
        term("rcsb_accession_info.initial_release_date", "greater_or_equal", "2024-05-01T00:00:00Z"),
    ])
    post24_ligands = rcsb_count([
        term("rcsb_entry_info.polymer_entity_count_protein", "greater", 0),
        term("rcsb_entry_info.nonpolymer_entity_count", "greater", 0),
        term("rcsb_accession_info.initial_release_date", "greater_or_equal", "2024-05-01T00:00:00Z"),
    ])
    post24_rna = rcsb_count([
        term("rcsb_entry_info.polymer_entity_count_RNA", "greater", 0),
        term("rcsb_accession_info.initial_release_date", "greater_or_equal", "2024-05-01T00:00:00Z"),
    ])

    added_since_casp13 = pdb_total - pdb_pre_casp13
    het_pct = round(100.0 * post24_heteromers / post24_all_prot, 2) if post24_all_prot > 0 else 0.0
    lig_pct = round(100.0 * post24_ligands / post24_all_prot, 2) if post24_all_prot > 0 else 0.0

    print(f"Crossref: {source_meta['authors'][0]} ({source_meta['year']}) - {source_meta['title']} [{source_meta['cited_by_count_crossref']} cites]")
    print("\nLive RCSB PDB Temporal & Modality Audit:")
    print(f"  Protein PDB entries pre-CASP13 (2018-05-01): {pdb_pre_casp13:,}")
    print(f"  Protein PDB entries live total:              {pdb_total:,} (+{added_since_casp13:,} since CASP13)")
    print(f"  Post-2024-05-01 protein entries:             {post24_all_prot:,}")
    print(f"    - Heteromeric multimers (>=2 chains):      {post24_heteromers:,} ({het_pct}%)")
    print(f"    - Protein + small-molecule ligands:        {post24_ligands:,} ({lig_pct}%)")
    print(f"    - RNA-containing structures:               {post24_rna:,}")

    key_numbers = {
        "pdb_protein_pre_casp13_2018": pdb_pre_casp13,
        "pdb_protein_total_live": pdb_total,
        "pdb_protein_added_since_casp13": added_since_casp13,
        "post2024_protein_entries": post24_all_prot,
        "post2024_heteromeric_multimers": post24_heteromers,
        "post2024_heteromer_pct": het_pct,
        "post2024_protein_ligand_entries": post24_ligands,
        "post2024_protein_ligand_pct": lig_pct,
        "post2024_rna_entries": post24_rna,
        "overlapping_casp_entries_in_catalog": ["PROT-40012 (CASP13)", "PROT-40011 (CASP14)", "PROT-40049 (CASP15)"],
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): PROT-40012 cites the 2019 CASP13 overview (and duplicates "
            f"PROT-40011/CASP14 and PROT-40049/CASP15). Since CASP13 (2018-05-01), RCSB PDB has added "
            f"{added_since_casp13:,} protein structures (from {pdb_pre_casp13:,} to {pdb_total:,}), "
            "making all CASP13 monomer targets leaked and superseded by AlphaFold2. Meanwhile, among "
            f"{post24_all_prot:,} post-2024-05-01 PDB entries, {post24_heteromers:,} ({het_pct}%) are "
            f"heteromeric multimers, {post24_ligands:,} ({lig_pct}%) contain small-molecule ligands, "
            f"and {post24_rna:,} contain RNA—confirming PROT-40012 must be reformulated around "
            "prospective blind multimer/ligand/RNA/ensemble evaluation."
        ),
    }

    results = {
        "problem_id": "PROT-40012",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "rcsb_search_v2": "https://search.rcsb.org/rcsbsearch/v2/query",
        },
        "key_numbers": key_numbers,
        "rcsb_pdb_audit": {
            "pre_casp13_2018_05": pdb_pre_casp13,
            "total_live": pdb_total,
            "post_2024_05_all_protein": post24_all_prot,
            "post_2024_05_heteromers": post24_heteromers,
            "post_2024_05_protein_ligand": post24_ligands,
            "post_2024_05_rna": post24_rna,
        },
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40012.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = pdb_total > pdb_pre_casp13 > 0 and post24_all_prot > 0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

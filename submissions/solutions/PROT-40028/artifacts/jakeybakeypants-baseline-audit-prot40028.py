#!/usr/bin/env python3
"""
Zero-dependency Python 3.12 live API baseline audit for PROT-40028:
"Machine learning in protein structure prediction"
(Current Opinion in Chemical Biology, 2021; DOI: 10.1016/j.cbpa.2021.04.005)

Queries live public APIs:
  1. Crossref REST API: verifies the primary 2021 review article (pre-AF2 code release /
     pre-AF3 era) and contrasts it with AlphaFold2 (2021) and AlphaFold 3 (2024).
  2. RCSB PDB v2 Search API: quantifies PDB growth across the 2021-07-01 (AF2 release)
     and 2024-05-01 (AF3 release) temporal cutoffs, and breaks down strictly post-AF3
     structures into heteromultimers, protein-nucleic-acid complexes, and ligand-bound
     complexes—exposing the unnamed-2021-baseline and monomer-only loopholes.

Produces: jakeybakeypants-baseline-results-prot40028.json
"""

from __future__ import annotations

import json
import sys
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (PROT-40028; mailto:audit@unsolved-science.org)"
TIMEOUT_SEC = 25


def http_json(url: str, data: dict[str, Any] | None = None) -> dict[str, Any]:
    headers = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    body = None
    if data is not None:
        body = json.dumps(data).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=body, headers=headers)
    with urllib.request.urlopen(req, timeout=TIMEOUT_SEC) as resp:
        raw = resp.read().decode("utf-8").strip()
        return json.loads(raw) if raw else {}


def query_crossref(doi: str) -> dict[str, Any]:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
    payload = http_json(url)
    msg = payload["message"]
    title = (msg.get("title") or [""])[0]
    journal = (msg.get("container-title") or [""])[0]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])[:5]
    ]
    year = None
    for key in ("published-print", "published-online", "issued", "created"):
        parts = (msg.get(key) or {}).get("date-parts")
        if parts and parts[0]:
            year = parts[0][0]
            break
    return {
        "doi": doi,
        "title": title,
        "journal": journal,
        "year": year,
        "authors_first5": authors,
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
        "type": msg.get("type"),
    }


def query_rcsb_count(nodes: list[dict[str, Any]]) -> int:
    url = "https://search.rcsb.org/rcsbsearch/v2/query"
    query: dict[str, Any]
    if len(nodes) == 1:
        query = nodes[0]
    else:
        query = {"type": "group", "logical_operator": "and", "nodes": nodes}
    payload = {
        "query": query,
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    resp = http_json(url, data=payload)
    return int(resp.get("total_count", 0))


def main() -> int:
    out_path = Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40028.json"

    crossref_dois = [
        ("primary_review_2021", "10.1016/j.cbpa.2021.04.005"),
        ("alphafold2_2021", "10.1038/s41586-021-03819-2"),
        ("alphafold3_2024", "10.1038/s41586-024-07487-w"),
    ]
    literature: dict[str, Any] = {}
    for label, doi in crossref_dois:
        literature[label] = query_crossref(doi)
        time.sleep(0.2)

    protein_node = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "rcsb_entry_info.polymer_entity_count_protein",
            "operator": "greater_or_equal",
            "value": 1,
        },
    }
    post_af2_node = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "rcsb_accession_info.initial_release_date",
            "operator": "greater_or_equal",
            "value": "2021-07-01T00:00:00Z",
        },
    }
    post_af3_node = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "rcsb_accession_info.initial_release_date",
            "operator": "greater_or_equal",
            "value": "2024-05-01T00:00:00Z",
        },
    }

    total_pdb = query_rcsb_count([protein_node])
    time.sleep(0.15)
    post_af2_total = query_rcsb_count([protein_node, post_af2_node])
    time.sleep(0.15)
    post_af3_total = query_rcsb_count([protein_node, post_af3_node])
    time.sleep(0.15)
    post_af3_hetero = query_rcsb_count([
        post_af3_node,
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                "operator": "greater_or_equal",
                "value": 2,
            },
        },
    ])
    time.sleep(0.15)
    post_af3_nucleic = query_rcsb_count([
        protein_node,
        post_af3_node,
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_entry_info.polymer_entity_count_nucleic_acid",
                "operator": "greater_or_equal",
                "value": 1,
            },
        },
    ])
    time.sleep(0.15)
    post_af3_ligand = query_rcsb_count([
        protein_node,
        post_af3_node,
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_entry_info.nonpolymer_entity_count",
                "operator": "greater_or_equal",
                "value": 1,
            },
        },
    ])

    rcsb_audit = {
        "total_protein_pdb_entries": total_pdb,
        "pre_af2_2021_07_01_entries": total_pdb - post_af2_total,
        "post_af2_2021_07_01_entries": post_af2_total,
        "post_af2_share_of_pdb_pct": round(100.0 * post_af2_total / total_pdb, 2) if total_pdb else 0.0,
        "post_af3_2024_05_01_entries": post_af3_total,
        "post_af3_heteromultimer_ge2_entities": post_af3_hetero,
        "post_af3_heteromultimer_pct": round(100.0 * post_af3_hetero / post_af3_total, 2) if post_af3_total else 0.0,
        "post_af3_protein_nucleic_acid_complexes": post_af3_nucleic,
        "post_af3_protein_nucleic_acid_pct": round(100.0 * post_af3_nucleic / post_af3_total, 2) if post_af3_total else 0.0,
        "post_af3_ligand_bound_entries": post_af3_ligand,
        "post_af3_ligand_bound_pct": round(100.0 * post_af3_ligand / post_af3_total, 2) if post_af3_total else 0.0,
    }

    result = {
        "problem_id": "PROT-40028",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version.split()[0],
        "literature_crossref": literature,
        "rcsb_temporal_and_complex_audit": rcsb_audit,
        "key_loophole_findings": {
            "obsolete_2021_review_and_unnamed_baseline": (
                f"PROT-40028 cites a 2021 Current Opinion in Chemical Biology review "
                f"({literature['primary_review_2021']['is_referenced_by_count']} Crossref citations) "
                "published before AlphaFold2 open-source weights and AlphaFold 3, yet specifies an "
                "unnamed 'baseline on blind PDB/CASP split' and placeholder verifier 'verifiers/pending/prot-40028'. "
                "Beating a 2021-era monomer baseline (trRosetta/RaptorX) is trivial today."
            ),
            "post_cutoff_leakage_and_multimodal_complex_shift": (
                f"Since 2021-07-01, {post_af2_total:,} ({rcsb_audit['post_af2_share_of_pdb_pct']}%) of all "
                f"{total_pdb:,} protein PDB entries were released. Among {post_af3_total:,} strictly post-AF3 "
                f"(>=2024-05-01) protein entries, {post_af3_hetero:,} ({rcsb_audit['post_af3_heteromultimer_pct']}%) "
                f"are heteromultimers, {post_af3_nucleic:,} ({rcsb_audit['post_af3_protein_nucleic_acid_pct']}%) "
                f"are protein-nucleic-acid complexes, and {post_af3_ligand:,} ({rcsb_audit['post_af3_ligand_bound_pct']}%) "
                "contain bound non-polymer ligands—proving monomer-only RMSD/lDDT misses the true post-2024 ML frontier."
            ),
        },
    }

    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(rcsb_audit, indent=2))
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

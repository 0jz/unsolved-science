#!/usr/bin/env python3
"""
Zero-dependency Python 3.12 live API baseline audit for PROT-40048:
"Easy and accurate protein structure prediction using ColabFold"
(Kim et al., Nature Protocols, 2024/2025; DOI: 10.1038/s41596-024-01060-5)

Queries live public APIs:
  1. Crossref REST API: compares PROT-40048 (Nature Protocols tutorial) against
     PROT-40002 (Nature Methods original ColabFold paper, DOI 10.1038/s41592-022-01488-1)
     to prove direct catalog duplication and shared authorship/tool scope.
  2. RCSB PDB v2 Search API: quantifies strictly post-cutoff (release_date >= 2024-09-01)
     protein entries broken down by heteromultimers (>=2 distinct protein entities),
     large complexes (>=4 distinct protein entities), and viral/shallow-MSA targets
     (NCBI taxonomy 10239), exposing the monomer/deep-MSA/mutable-server loopholes.

Produces: jakeybakeypants-baseline-results-prot40048.json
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

USER_AGENT = "unsolved-science-spec-audit/1.0 (PROT-40048; mailto:audit@unsolved-science.org)"
TIMEOUT_SEC = 25
CUTOFF_DATE = "2024-09-01T00:00:00Z"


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
        for a in (msg.get("author") or [])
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
        "author_count": len(authors),
        "authors": authors,
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
        "type": msg.get("type"),
    }


def query_rcsb_count(nodes: list[dict[str, Any]]) -> int:
    url = "https://search.rcsb.org/rcsbsearch/v2/query"
    payload = {
        "query": {
            "type": "group",
            "logical_operator": "and",
            "nodes": nodes,
        },
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    resp = http_json(url, data=payload)
    return int(resp.get("total_count", 0))


def main() -> int:
    out_path = Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40048.json"

    p48 = query_crossref("10.1038/s41596-024-01060-5")
    time.sleep(0.2)
    p02 = query_crossref("10.1038/s41592-022-01488-1")
    time.sleep(0.2)

    shared_authors = sorted(set(p48["authors"]) & set(p02["authors"]))

    post_cutoff_node = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "rcsb_accession_info.initial_release_date",
            "operator": "greater_or_equal",
            "value": CUTOFF_DATE,
        },
    }
    protein_node = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "rcsb_entry_info.polymer_entity_count_protein",
            "operator": "greater_or_equal",
            "value": 1,
        },
    }

    total_post = query_rcsb_count([post_cutoff_node, protein_node])
    time.sleep(0.15)
    heteromultimer_post = query_rcsb_count([
        post_cutoff_node,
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
    large_complex_post = query_rcsb_count([
        post_cutoff_node,
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                "operator": "greater_or_equal",
                "value": 4,
            },
        },
    ])
    time.sleep(0.15)
    viral_post = query_rcsb_count([
        post_cutoff_node,
        protein_node,
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_entity_source_organism.taxonomy_lineage.name",
                "operator": "exact_match",
                "value": "Viruses",
            },
        },
    ])

    rcsb_post_cutoff = {
        "cutoff_date_utc": CUTOFF_DATE,
        "post_cutoff_protein_entries": total_post,
        "post_cutoff_heteromultimer_ge2_entities": heteromultimer_post,
        "post_cutoff_heteromultimer_share_pct": round(100.0 * heteromultimer_post / total_post, 2) if total_post else 0.0,
        "post_cutoff_large_complex_ge4_entities": large_complex_post,
        "post_cutoff_large_complex_share_pct": round(100.0 * large_complex_post / total_post, 2) if total_post else 0.0,
        "post_cutoff_viral_lineage_entries": viral_post,
        "post_cutoff_viral_share_pct": round(100.0 * viral_post / total_post, 2) if total_post else 0.0,
    }

    result = {
        "problem_id": "PROT-40048",
        "duplicate_of_problem_id": "PROT-40002",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version.split()[0],
        "crossref_duplication_audit": {
            "PROT_40048_protocol": p48,
            "PROT_40002_method": p02,
            "shared_authors": shared_authors,
            "shared_author_count": len(shared_authors),
        },
        "rcsb_post_cutoff_blind_split_audit": rcsb_post_cutoff,
        "key_loophole_findings": {
            "direct_catalog_duplication": (
                f"PROT-40048 ({p48['journal']} {p48['year']}, {p48['is_referenced_by_count']} Crossref cites) "
                f"is the step-by-step protocol/tutorial for the exact same ColabFold software as PROT-40002 "
                f"({p02['journal']} {p02['year']}, {p02['is_referenced_by_count']} Crossref cites), sharing "
                f"{len(shared_authors)} authors ({', '.join(shared_authors)})."
            ),
            "mutable_remote_msa_server_and_unpinned_weights": (
                "Default ColabFold notebooks query mutable remote MMseqs2 MSA servers (api.colabfold.com) "
                "and rolling PDB100 templates, breaking offline reproducibility and leaking post-cutoff homologs."
            ),
            "heteromultimer_and_shallow_msa_blind_spot": (
                f"Since {CUTOFF_DATE[:10]}, RCSB PDB released {total_post:,} protein entries, of which "
                f"{heteromultimer_post:,} ({rcsb_post_cutoff['post_cutoff_heteromultimer_share_pct']}%) are "
                f"heteromultimers (>=2 distinct protein entities), {large_complex_post:,} "
                f"({rcsb_post_cutoff['post_cutoff_large_complex_share_pct']}%) are >=4-entity complexes, "
                f"and {viral_post:,} ({rcsb_post_cutoff['post_cutoff_viral_share_pct']}%) are viral-lineage "
                "structures (classic shallow-MSA regime)—exposing why monomer-only RMSD/lDDT with known "
                "stoichiometry hides ColabFold's true failure modes."
            ),
        },
    }

    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "shared_authors": shared_authors,
        "rcsb_post_cutoff": rcsb_post_cutoff,
    }, indent=2))
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

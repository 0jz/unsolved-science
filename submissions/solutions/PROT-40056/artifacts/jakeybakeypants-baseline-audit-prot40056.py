#!/usr/bin/env python3
"""
Zero-dependency Python 3.12 live API baseline audit for PROT-40056:
"De novo protein design by citizen scientists"
(Koepnick et al., Nature, 2019; DOI: 10.1038/s41586-019-1274-4)

Queries live public APIs:
  1. Crossref REST API: verifies the primary 2019 Nature Foldit de novo design paper
     and foundational Foldit/crowdsourcing & automated design baselines
     (Cooper et al. Nature 2010; Watson et al. RFdiffusion Nature 2023).
  2. RCSB PDB v2 Search + Core Data API: retrieves every experimental PDB structure
     deposited under DOI 10.1038/s41586-019-1274-4 (PDB IDs, experimental method,
     resolution, chain length, release date) to quantify the massive funnel from
     crowdsourced submissions to solved structures and expose the CASP-metric,
     expert-triage, and compute/human-hour denominator loopholes.

Produces: jakeybakeypants-baseline-results-prot40056.json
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

USER_AGENT = "unsolved-science-spec-audit/1.0 (PROT-40056; mailto:audit@unsolved-science.org)"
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


def query_rcsb_entries_for_doi(doi: str) -> list[str]:
    url = "https://search.rcsb.org/rcsbsearch/v2/query"
    payload = {
        "query": {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_primary_citation.pdbx_database_id_DOI",
                "operator": "exact_match",
                "value": doi,
            },
        },
        "return_type": "entry",
        "request_options": {"paginate": {"start": 0, "rows": 50}},
    }
    resp = http_json(url, data=payload)
    return [r["identifier"] for r in resp.get("result_set", [])]


def fetch_rcsb_entry_summary(pdb_id: str) -> dict[str, Any]:
    entry = http_json(f"https://data.rcsb.org/rest/v1/core/entry/{pdb_id}")
    info = entry.get("rcsb_entry_info", {})
    exptl = (entry.get("exptl") or [{}])[0]
    res = info.get("resolution_combined")
    return {
        "pdb_id": pdb_id,
        "title": (entry.get("struct") or {}).get("title"),
        "method": exptl.get("method"),
        "resolution_angstrom": res[0] if isinstance(res, list) and res else None,
        "deposited_polymer_monomer_count": info.get("deposited_polymer_monomer_count"),
        "polymer_entity_count_protein": info.get("polymer_entity_count_protein"),
        "release_date": (entry.get("rcsb_accession_info") or {}).get("initial_release_date"),
    }


def main() -> int:
    out_path = Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40056.json"

    crossref_dois = [
        ("primary_paper_foldit_2019", "10.1038/s41586-019-1274-4"),
        ("foldit_original_2010", "10.1038/nature09304"),
        ("rfdiffusion_2023", "10.1038/s41586-023-06415-8"),
    ]
    literature: dict[str, Any] = {}
    for label, doi in crossref_dois:
        literature[label] = query_crossref(doi)
        time.sleep(0.2)

    pdb_ids = query_rcsb_entries_for_doi("10.1038/s41586-019-1274-4")
    pdb_details = []
    for pid in pdb_ids:
        pdb_details.append(fetch_rcsb_entry_summary(pid))
        time.sleep(0.15)

    # Also check total Foldit-mentioning PDB entries via full-text search
    foldit_pdb_resp = http_json(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        data={
            "query": {
                "type": "terminal",
                "service": "full_text",
                "parameters": {"value": "Foldit"},
            },
            "return_type": "entry",
            "request_options": {"return_counts": True},
        },
    )
    foldit_pdb_total = int(foldit_pdb_resp.get("total_count", 0))

    lengths = [
        d["deposited_polymer_monomer_count"]
        for d in pdb_details
        if d.get("deposited_polymer_monomer_count") is not None
    ]
    result = {
        "problem_id": "PROT-40056",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version.split()[0],
        "literature_crossref": literature,
        "rcsb_primary_doi_audit": {
            "primary_doi": "10.1038/s41586-019-1274-4",
            "deposited_pdb_count": len(pdb_details),
            "deposited_pdb_ids": pdb_ids,
            "monomer_length_range": [min(lengths), max(lengths)] if lengths else None,
            "entries": pdb_details,
            "total_pdb_entries_mentioning_foldit": foldit_pdb_total,
        },
        "key_loophole_findings": {
            "casp_folding_metric_mismatch": (
                f"PROT-40056 cites Koepnick et al. (Nature 2019, {literature['primary_paper_foldit_2019']['is_referenced_by_count']} "
                "Crossref citations), a crowdsourced human-in-the-loop de novo protein design study using Foldit, "
                "yet the problem card assigns boilerplate CASP/PDB/PED structure-prediction RMSD/lDDT criteria "
                "and a non-existent verifier ('verifiers/pending/prot-40056')."
            ),
            "selection_funnel_and_expert_triage_confounding": (
                f"Only {len(pdb_details)} experimental PDB structures ({', '.join(pdb_ids)}) were deposited under "
                "the primary DOI (and only "
                f"{foldit_pdb_total} PDB entries mention Foldit overall). Reporting solved-structure RMSD without "
                "full selection-funnel denominators (raw player submissions -> automated/expert triage -> DNA ordered "
                "-> soluble monomeric expression -> solved structure) confounds citizen-scientist design capability "
                "with post-hoc expert curation and Rosetta/AF2 filtering."
            ),
            "human_vs_ai_resource_and_reproducibility_loophole": (
                "Human crowdsourcing is non-deterministic and unrepeatable in a Docker container unless evaluated "
                "via a standardized human-in-the-loop protocol logging total human-hours, player count, score-function "
                "constraints, and head-to-head fixed-budget comparison against automated generative baselines "
                "(RFdiffusion+ProteinMPNN)."
            ),
        },
    }

    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "crossref_primary_citations": literature["primary_paper_foldit_2019"]["is_referenced_by_count"],
        "deposited_pdb_count": len(pdb_details),
        "deposited_pdb_ids": pdb_ids,
        "total_pdb_mentioning_foldit": foldit_pdb_total,
    }, indent=2))
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Zero-dependency Python 3.12 live API baseline audit for PROT-40054:
"What has de novo protein design taught us about protein folding and biophysics?"
(Baker, Protein Science, 2019; DOI: 10.1002/pro.3588)

Queries live public APIs:
  1. Crossref REST API: verifies the primary 2019 Protein Science review article and
     landmark de novo folding/stability benchmarks (Rocklin et al. Science 2017;
     Tsuboyama et al. Nature 2023 Mega-scale folding stability).
  2. RCSB PDB v2 Search API: audits all 'DE NOVO PROTEIN' entries vs. total protein
     PDB entries, stratified by size (small <=120 aa vs. large >=250 aa),
     bound non-polymer ligands (functional holo vs. inert apo scaffolds), and
     deposition era (pre-2019 vs. >=2019), exposing the idealized-apo-scaffold
     bias and static-RMSD-vs-biophysics loophole.

Produces: jakeybakeypants-baseline-results-prot40054.json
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

USER_AGENT = "unsolved-science-spec-audit/1.0 (PROT-40054; mailto:audit@unsolved-science.org)"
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
    out_path = Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40054.json"

    crossref_dois = [
        ("primary_review_2019", "10.1002/pro.3588"),
        ("rocklin_2017_protease_stability", "10.1126/science.aan0693"),
        ("tsuboyama_2023_megascale_stability", "10.1038/s41586-023-06328-6"),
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
    de_novo_node = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "struct_keywords.pdbx_keywords",
            "operator": "contains_phrase",
            "value": "DE NOVO PROTEIN",
        },
    }

    total_pdb = query_rcsb_count([protein_node])
    time.sleep(0.15)
    de_novo_total = query_rcsb_count([protein_node, de_novo_node])
    time.sleep(0.15)
    de_novo_pre2019 = query_rcsb_count([
        protein_node,
        de_novo_node,
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_accession_info.initial_release_date",
                "operator": "less",
                "value": "2019-01-01T00:00:00Z",
            },
        },
    ])
    time.sleep(0.15)
    de_novo_small_le120 = query_rcsb_count([
        protein_node,
        de_novo_node,
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "entity_poly.rcsb_sample_sequence_length",
                "operator": "less_or_equal",
                "value": 120,
            },
        },
    ])
    time.sleep(0.15)
    de_novo_large_ge250 = query_rcsb_count([
        protein_node,
        de_novo_node,
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "entity_poly.rcsb_sample_sequence_length",
                "operator": "greater_or_equal",
                "value": 250,
            },
        },
    ])
    time.sleep(0.15)
    de_novo_with_ligand = query_rcsb_count([
        protein_node,
        de_novo_node,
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
    time.sleep(0.15)
    de_novo_nmr = query_rcsb_count([
        protein_node,
        de_novo_node,
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "exptl.method",
                "operator": "exact_match",
                "value": "SOLUTION NMR",
            },
        },
    ])

    de_novo_post2019 = de_novo_total - de_novo_pre2019
    rcsb_audit = {
        "total_protein_pdb_entries": total_pdb,
        "de_novo_total_entries": de_novo_total,
        "de_novo_share_of_pdb_pct": round(100.0 * de_novo_total / total_pdb, 3) if total_pdb else 0.0,
        "de_novo_pre_2019_entries": de_novo_pre2019,
        "de_novo_2019_and_later_entries": de_novo_post2019,
        "de_novo_post_2019_share_pct": round(100.0 * de_novo_post2019 / de_novo_total, 2) if de_novo_total else 0.0,
        "de_novo_small_chain_le120aa": de_novo_small_le120,
        "de_novo_small_chain_share_pct": round(100.0 * de_novo_small_le120 / de_novo_total, 2) if de_novo_total else 0.0,
        "de_novo_large_chain_ge250aa": de_novo_large_ge250,
        "de_novo_large_chain_share_pct": round(100.0 * de_novo_large_ge250 / de_novo_total, 2) if de_novo_total else 0.0,
        "de_novo_with_nonpolymer_ligand": de_novo_with_ligand,
        "de_novo_apo_only_entries": de_novo_total - de_novo_with_ligand,
        "de_novo_solution_nmr_entries": de_novo_nmr,
    }

    result = {
        "problem_id": "PROT-40054",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version.split()[0],
        "literature_crossref": literature,
        "rcsb_de_novo_biophysics_audit": rcsb_audit,
        "key_loophole_findings": {
            "review_article_and_casp_metric_mismatch": (
                f"PROT-40054 cites a 2019 Protein Science retrospective review ({literature['primary_review_2019']['is_referenced_by_count']} "
                "Crossref citations) asking what de novo protein design has taught us about folding and biophysics, "
                "yet the problem card assigns boilerplate CASP/PDB/PED structure-prediction RMSD/lDDT criteria "
                "and a placeholder verifier ('verifiers/pending/prot-40054')."
            ),
            "idealized_small_scaffold_bias": (
                f"Across {total_pdb:,} protein PDB entries, only {de_novo_total:,} ({rcsb_audit['de_novo_share_of_pdb_pct']}%) "
                f"are DE NOVO PROTEIN structures, of which {de_novo_small_le120:,} ({rcsb_audit['de_novo_small_chain_share_pct']}%) "
                f"contain small chains <=120 aa while only {de_novo_large_ge250:,} ({rcsb_audit['de_novo_large_chain_share_pct']}%) "
                "contain chains >=250 aa—demonstrating heavy bias toward small idealized scaffolds rather than "
                "strained multi-domain or functional folding landscapes."
            ),
            "static_rmsd_blind_to_folding_thermodynamics_and_kinetics": (
                "Static backbone RMSD/pLDDT cannot predict folding free energy (dG_fold), mutational ddG, "
                "buried polar hydrogen-bond penalties, molten-globule vs. cooperative two-state folding "
                "(CD/DSC/1D-2D NMR), or folding/unfolding kinetics (k_f, k_u)."
            ),
        },
    }

    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(rcsb_audit, indent=2))
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

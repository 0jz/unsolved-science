#!/usr/bin/env python3
"""
Zero-dependency Python 3.12 live API baseline audit for PROT-40033:
"Controllable protein design with language models"
(Ferruz & Hoecker, Nature Machine Intelligence, 2022; DOI: 10.1038/s42256-022-00499-z)

Queries live public APIs:
  1. Crossref REST API: verifies primary paper and landmark controllable pLM papers
     (ProGen, ProtGPT2).
  2. UniProtKB REST API: quantifies total vs. reviewed (Swiss-Prot) vs. protein-level
     experimental-evidence (PE=1) sequence counts across four canonical controllable pLM
     enzyme families (lysozyme, chorismate mutase, malate dehydrogenase, beta-lactamase).
  3. RCSB PDB v2 Search API: quantifies experimental 3D structure counts per family
     to expose the sequence-vs-structure asymmetry and the CASP folding-metric mismatch.

Produces: jakeybakeypants-baseline-results-prot40033.json
"""

from __future__ import annotations

import json
import os
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (PROT-40033; mailto:audit@unsolved-science.org)"
TIMEOUT_SEC = 25


def http_json(url: str, data: dict[str, Any] | None = None) -> tuple[dict[str, Any], dict[str, str]]:
    headers = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    body = None
    if data is not None:
        body = json.dumps(data).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=body, headers=headers)
    with urllib.request.urlopen(req, timeout=TIMEOUT_SEC) as resp:
        raw = resp.read().decode("utf-8")
        resp_headers = {k.lower(): v for k, v in resp.headers.items()}
        return json.loads(raw), resp_headers


def query_crossref(doi: str) -> dict[str, Any]:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
    payload, _ = http_json(url)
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


def query_uniprot_count(query: str) -> int:
    params = urllib.parse.urlencode({"query": query, "format": "json", "size": 1})
    url = f"https://rest.uniprot.org/uniprotkb/search?{params}"
    _, headers = http_json(url)
    total = headers.get("x-total-results")
    if total is None:
        raise RuntimeError(f"Missing x-total-results header for UniProt query: {query}")
    return int(total)


def query_rcsb_ec_count(ec_number: str) -> int:
    url = "https://search.rcsb.org/rcsbsearch/v2/query"
    payload = {
        "query": {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_polymer_entity.rcsb_ec_lineage.id",
                "operator": "exact_match",
                "value": ec_number,
            },
        },
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    resp, _ = http_json(url, data=payload)
    return int(resp.get("total_count", 0))


def main() -> int:
    out_path = Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40033.json"

    crossref_dois = [
        ("primary_paper", "10.1038/s42256-022-00499-z"),
        ("progen_2023", "10.1038/s41587-022-01618-2"),
        ("protgpt2_2022", "10.1038/s41467-022-32007-7"),
    ]
    literature: dict[str, Any] = {}
    for label, doi in crossref_dois:
        literature[label] = query_crossref(doi)
        time.sleep(0.2)

    families = [
        {
            "name": "Lysozyme (ProGen primary wet-lab family)",
            "ec": "3.2.1.17",
            "pfam": "PF00959",
        },
        {
            "name": "Chorismate mutase (ProGen / bmDCA benchmark family)",
            "ec": "5.4.99.5",
            "pfam": "PF01817",
        },
        {
            "name": "Malate dehydrogenase (ProGen benchmark family)",
            "ec": "1.1.1.37",
            "pfam": "PF00056",
        },
        {
            "name": "Class A beta-lactamase (canonical DMS / pLM family)",
            "ec": "3.5.2.6",
            "pfam": "PF13354",
        },
    ]

    family_audit: list[dict[str, Any]] = []
    totals = {
        "uniprot_ec_total": 0,
        "uniprot_ec_reviewed": 0,
        "uniprot_ec_pe1_experimental": 0,
        "rcsb_pdb_entries": 0,
    }

    for fam in families:
        ec = fam["ec"]
        total_u = query_uniprot_count(f"ec:{ec}")
        time.sleep(0.15)
        rev_u = query_uniprot_count(f"ec:{ec} AND reviewed:true")
        time.sleep(0.15)
        pe1_u = query_uniprot_count(f"ec:{ec} AND reviewed:true AND existence:1")
        time.sleep(0.15)
        pdb_n = query_rcsb_ec_count(ec)
        time.sleep(0.15)

        reviewed_pct = round(100.0 * rev_u / total_u, 3) if total_u else 0.0
        pe1_pct = round(100.0 * pe1_u / total_u, 4) if total_u else 0.0
        pdb_per_1000_seq = round(1000.0 * pdb_n / total_u, 3) if total_u else 0.0

        row = {
            "family": fam["name"],
            "ec_number": ec,
            "pfam_reference": fam["pfam"],
            "uniprot_ec_total": total_u,
            "uniprot_ec_reviewed_swissprot": rev_u,
            "uniprot_ec_reviewed_pe1_experimental": pe1_u,
            "rcsb_pdb_entries": pdb_n,
            "reviewed_fraction_pct": reviewed_pct,
            "pe1_experimental_fraction_pct": pe1_pct,
            "pdb_entries_per_1000_uniprot_seqs": pdb_per_1000_seq,
        }
        family_audit.append(row)
        totals["uniprot_ec_total"] += total_u
        totals["uniprot_ec_reviewed"] += rev_u
        totals["uniprot_ec_pe1_experimental"] += pe1_u
        totals["rcsb_pdb_entries"] += pdb_n

    totals["aggregate_reviewed_pct"] = round(
        100.0 * totals["uniprot_ec_reviewed"] / totals["uniprot_ec_total"], 3
    )
    totals["aggregate_pe1_experimental_pct"] = round(
        100.0 * totals["uniprot_ec_pe1_experimental"] / totals["uniprot_ec_total"], 4
    )
    totals["aggregate_pdb_per_1000_seqs"] = round(
        1000.0 * totals["rcsb_pdb_entries"] / totals["uniprot_ec_total"], 3
    )

    result = {
        "problem_id": "PROT-40033",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version.split()[0],
        "literature_crossref": literature,
        "family_control_tag_and_structure_audit": family_audit,
        "aggregate_summary": totals,
        "key_loophole_findings": {
            "metric_mismatch": (
                "PROT-40033 is a controllable generative protein design paper (Ferruz & Hoecker 2022), "
                "yet the problem card specifies a generic CASP/PDB/PED structure-prediction RMSD/lDDT criterion."
            ),
            "control_tag_memorization_risk": (
                f"Across 4 canonical enzyme EC control tags, UniProtKB holds {totals['uniprot_ec_total']:,} sequences "
                f"but only {totals['uniprot_ec_reviewed']:,} ({totals['aggregate_reviewed_pct']}%) are curated Swiss-Prot "
                f"and only {totals['uniprot_ec_pe1_experimental']:,} ({totals['aggregate_pe1_experimental_pct']}%) have "
                "protein-level experimental evidence (PE=1); unstratified conditional pLM sampling can memorize "
                "near-homologs (>50% seq-id) or noisy TrEMBL labels while failing true <30% seq-id novel design."
            ),
            "structure_vs_function_asymmetry": (
                f"Only {totals['rcsb_pdb_entries']:,} RCSB PDB entries exist across these 4 EC families "
                f"({totals['aggregate_pdb_per_1000_seqs']} entries per 1,000 UniProt sequences), proving static "
                "structure-prediction benchmarks cannot validate conditional catalytic function or wet-lab hit-rate denominators."
            ),
        },
    }

    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result["aggregate_summary"], indent=2))
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

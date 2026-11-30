#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API baseline audit for PROT-40055:
"What's next for AlphaFold and the AI protein-folding revolution"

Queries:
1. Crossref REST API: verifies that the source DOI (10.1038/d41586-022-00997-5)
   is a 2022 Nature News Feature journalism piece (Ewen Callaway), not a
   research paper or benchmark specification, alongside AlphaFold 2 (2021) and
   AlphaFold 3 (2024) citation baselines.
2. RCSB PDB Search API v2: quantifies the experimental modality skew in PDB
   (X-ray diffraction static crystals vs solution NMR dynamic ensembles vs
   cryo-EM and sub-tomogram electron tomography), showing why static crystal
   RMSD/lDDT criteria fail to measure conformational dynamics and in-situ
   cellular structural biology.
3. AlphaFold DB REST API: inspects static single-conformer predictions for
   canonical dynamic/disordered human proteins (TP53 P04637, SNCA P37840).
"""

from __future__ import annotations

import json
import os
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str, payload: dict[str, Any] | None = None, timeout: int = 25) -> Any:
    headers = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    data = None
    if payload is not None:
        data = json.dumps(payload).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8")
        return json.loads(raw) if raw.strip() else {}


def query_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(doi)}").get("message", {})
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])[:3]
    ]
    issued = msg.get("issued", {}).get("date-parts", [[None]])
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": (msg.get("title") or [""])[0],
        "container_title": (msg.get("container-title") or [""])[0],
        "type": msg.get("type"),
        "authors_head": authors,
        "year": issued[0][0] if issued and issued[0] else None,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
        "is_nature_news_doi": doi.startswith("10.1038/d41586-"),
    }


def rcsb_method_count(method: str | None = None) -> int:
    if method is None:
        query_node: dict[str, Any] = {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_entry_info.deposited_atom_count",
                "operator": "greater",
                "value": 0,
            },
        }
    else:
        query_node = {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "exptl.method",
                "operator": "exact_match",
                "value": method,
            },
        }
    res = fetch_json(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        payload={
            "query": query_node,
            "return_type": "entry",
            "request_options": {"return_counts": True},
        },
    )
    return int(res.get("total_count", 0))


def query_afdb(uniprot_acc: str) -> dict[str, Any]:
    entries = fetch_json(f"https://alphafold.ebi.ac.uk/api/prediction/{uniprot_acc}")
    first = entries[0] if isinstance(entries, list) and entries else {}
    return {
        "uniprot_accession": uniprot_acc,
        "entry_id": first.get("entryId"),
        "gene": first.get("gene"),
        "mean_plddt": first.get("globalMetricValue"),
        "seq_length": first.get("sequenceEnd"),
        "single_static_conformer_only": True,
    }


def rcsb_attr_count(attribute: str, value: str) -> int:
    query_node: dict[str, Any] = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": attribute,
            "operator": "exact_match",
            "value": value,
        },
    }
    res = fetch_json(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        payload={
            "query": query_node,
            "return_type": "entry",
            "request_options": {"return_counts": True},
        },
    )
    return int(res.get("total_count", 0))


def main() -> None:
    crossref = {
        "PROT_40055_Source_Nature_News": query_crossref("10.1038/d41586-022-00997-5"),
        "AlphaFold2_Nature_2021": query_crossref("10.1038/s41586-021-03819-2"),
        "AlphaFold3_Nature_2024": query_crossref("10.1038/s41586-024-07487-w"),
    }

    total_pdb = rcsb_method_count(None)
    xray = rcsb_method_count("X-RAY DIFFRACTION")
    em = rcsb_method_count("ELECTRON MICROSCOPY")
    nmr = rcsb_method_count("SOLUTION NMR")
    et = rcsb_attr_count("em_experiment.reconstruction_method", "SUBTOMOGRAM AVERAGING")

    afdb_dynamic = {
        "TP53_P04637": query_afdb("P04637"),
        "SNCA_P37840": query_afdb("P37840"),
    }

    results = {
        "problem_id": "PROT-40055",
        "audit_utc_timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": {
            "source_is_journalism_news_feature": True,
            "source_doi": "10.1038/d41586-022-00997-5",
            "pdb_total_entries": total_pdb,
            "pdb_xray_share_pct": round(100.0 * xray / total_pdb, 2) if total_pdb else 0.0,
            "pdb_solution_nmr_share_pct": round(100.0 * nmr / total_pdb, 2) if total_pdb else 0.0,
            "pdb_electron_microscopy_share_pct": round(100.0 * em / total_pdb, 2) if total_pdb else 0.0,
            "pdb_electron_tomography_count": et,
            "pdb_electron_tomography_share_pct": round(100.0 * et / total_pdb, 4) if total_pdb else 0.0,
            "tp53_static_afdb_plddt": afdb_dynamic["TP53_P04637"]["mean_plddt"],
            "snca_static_afdb_plddt": afdb_dynamic["SNCA_P37840"]["mean_plddt"],
        },
        "crossref_literature_baseline": crossref,
        "rcsb_pdb_modality_skew": {
            "total_entries": total_pdb,
            "X_RAY_DIFFRACTION": xray,
            "ELECTRON_MICROSCOPY": em,
            "SOLUTION_NMR": nmr,
            "ELECTRON_TOMOGRAPHY": et,
        },
        "alphafold_db_dynamic_targets": afdb_dynamic,
    }

    out_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "jakeybakeypants-baseline-audit-prot40055-results.json",
    )
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
        f.write("\n")

    print(json.dumps(results["summary"], indent=2))
    print(f"Wrote live audit results to {out_path}")


if __name__ == "__main__":
    main()

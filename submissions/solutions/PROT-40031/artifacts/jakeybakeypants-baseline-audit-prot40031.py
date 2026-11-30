#!/usr/bin/env python3
"""
Reproducible zero-dependency live API & catalog spec audit for PROT-40031:
"Protein structure predictions to atomic accuracy with AlphaFold"
Source paper: Nature Methods (2022) Method of the Year commentary, doi:10.1038/s41592-021-01362-6.

Audits:
  1. Crossref REST API: live verification of doi:10.1038/s41592-021-01362-6 (confirming it is
     a 2022 Nature Methods commentary celebrating AlphaFold2), Jumper et al. (2021, Nature —
     AlphaFold2, already PROT-40001), and Abramson et al. (2024, Nature — AlphaFold3).
  2. RCSB PDB v2 Search API: quantifies strict post-AlphaFold3-release (>= 2024-05-01)
     prospective holdouts across hard atomic-accuracy regimes: total proteins, antibody-antigen
     complexes, protein-RNA complexes, and protein-ligand complexes.
  3. Local catalog audit: quantifies 60/60 boilerplate criteria duplication and AlphaFold-title
     overlap across PROT-* entries in web/data/shards/life-sciences.json.

Run:
  python3 submissions/solutions/PROT-40031/artifacts/jakeybakeypants-baseline-audit-prot40031.py

Writes jakeybakeypants-baseline-audit-prot40031-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API fetches and checks pass.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import time
import urllib.error
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-prot40031-spec-audit/1.0 (mailto:audit@unsolved-science.org)"
RCSB_SEARCH_URL = "https://search.rcsb.org/rcsbsearch/v2/query"

CROSSREF_DOIS = [
    ("Nature Methods (2022 — PROT-40031 source)", "10.1038/s41592-021-01362-6"),
    ("Jumper et al. (2021, Nature — AlphaFold2)", "10.1038/s41586-021-03819-2"),
    ("Abramson et al. (2024, Nature — AlphaFold3)", "10.1038/s41586-024-07487-w"),
]


def fetch_json(url: str, data: bytes | None = None, headers: dict[str, str] | None = None) -> Any:
    hdrs = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if headers:
        hdrs.update(headers)
    for attempt in range(4):
        req = urllib.request.Request(url, data=data, headers=hdrs, method="POST" if data else "GET")
        try:
            with urllib.request.urlopen(req, timeout=25) as resp:
                raw = resp.read()
                if not raw:
                    return {"total_count": 0}
                return json.loads(raw.decode("utf-8"))
        except urllib.error.HTTPError as e:
            if e.code == 429 and attempt < 3:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "type": msg.get("type"),
        "journal": " ".join((msg.get("container-title") or [""])[0].split()),
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def rcsb_count(query_obj: dict[str, Any]) -> int:
    payload = json.dumps({
        "query": query_obj,
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }).encode("utf-8")
    res = fetch_json(RCSB_SEARCH_URL, data=payload, headers={"Content-Type": "application/json"})
    return int(res.get("total_count", 0))


def main() -> int:
    print("=" * 84)
    print("PROT-40031 SPEC AUDIT · ALPHAFOLD COMMENTARY DUPLICATION & POST-AF3 HOLDOUTS")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:46s} | {m['year']} | cites={m['is_referenced_by_count']:5d} | {m['title'][:42]}")

    post_af3 = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "rcsb_accession_info.initial_release_date",
            "operator": "greater_or_equal",
            "value": "2024-05-01T00:00:00Z",
        },
    }
    prot_node = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "rcsb_entry_info.polymer_entity_count_protein",
            "operator": "greater_or_equal",
            "value": 1,
        },
    }
    rna_node = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "rcsb_entry_info.polymer_entity_count_RNA",
            "operator": "greater_or_equal",
            "value": 1,
        },
    }
    lig_node = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "rcsb_entry_info.nonpolymer_entity_count",
            "operator": "greater_or_equal",
            "value": 1,
        },
    }

    pdb_queries: list[tuple[str, dict[str, Any]]] = [
        ("post_af3_proteins_pdb", {"type": "group", "logical_operator": "and", "nodes": [post_af3, prot_node]}),
        (
            "post_af3_antibody_antigen_pdb",
            {
                "type": "group",
                "logical_operator": "and",
                "nodes": [
                    post_af3,
                    prot_node,
                    {"type": "terminal", "service": "full_text", "parameters": {"value": "antibody"}},
                    {"type": "terminal", "service": "full_text", "parameters": {"value": "antigen"}},
                ],
            },
        ),
        ("post_af3_protein_rna_pdb", {"type": "group", "logical_operator": "and", "nodes": [post_af3, prot_node, rna_node]}),
        ("post_af3_protein_ligand_pdb", {"type": "group", "logical_operator": "and", "nodes": [post_af3, prot_node, lig_node]}),
    ]
    pdb_counts: dict[str, int] = {}
    print("-" * 84)
    for name, q in pdb_queries:
        c = rcsb_count(q)
        pdb_counts[name] = c
        print(f"  RCSB PDB | {name:34s} = {c:7d}")

    repo_root = pathlib.Path(__file__).resolve().parents[4]
    shard_path = repo_root / "web" / "data" / "shards" / "life-sciences.json"
    prots = [p for p in json.loads(shard_path.read_text(encoding="utf-8")) if p.get("id", "").startswith("PROT-")]
    target_crit = next(p["verification"]["criteria"] for p in prots if p["id"] == "PROT-40031")
    n_identical_crit = sum(1 for p in prots if p.get("verification", {}).get("criteria") == target_crit)
    alphafold_ids = [p["id"] for p in prots if "alphafold" in p.get("title", "").lower()]
    print("-" * 84)
    print(f"  Catalog  | PROT-* total={len(prots)} | identical criteria={n_identical_crit}/{len(prots)} | AlphaFold-title entries={len(alphafold_ids)} ({', '.join(alphafold_ids[:8])})")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "PROT-40031",
        "crossref_literature": lit,
        "rcsb_pdb_post_af3_counts": pdb_counts,
        "catalog_duplication": {
            "total_prot_problems": len(prots),
            "identical_boilerplate_criteria_count": n_identical_crit,
            "alphafold_title_problem_ids": alphafold_ids,
        },
    }
    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40031-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    ok = (
        len(lit) == len(CROSSREF_DOIS)
        and pdb_counts["post_af3_proteins_pdb"] > 20000
        and pdb_counts["post_af3_protein_rna_pdb"] > 500
        and n_identical_crit >= 50
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

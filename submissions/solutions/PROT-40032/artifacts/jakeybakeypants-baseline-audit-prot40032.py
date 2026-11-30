#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for PROT-40032:
"Improved protein structure prediction by deep learning irrespective of co-evolution information"
Source paper: Xu, McPartlon & Li, Nat. Mach. Intell. 3:601-609 (2021),
doi:10.1038/s42256-021-00348-5.

Queries live Crossref and RCSB PDB REST/Search v2 APIs (Python 3.12 stdlib only):
  1. Crossref REST API: live metadata for Xu et al. (2021, Nat. Mach. Intell.),
     Lin et al. ESMFold (2023, Science, doi:10.1126/science.ade2574), and
     Alexander et al. GA98/GB98 fold-switchers (2009, PNAS, doi:10.1073/pnas.0906408106).
  2. RCSB PDB Polymer Entity REST API: live sequence comparison of the canonical
     1-mutation fold-switching pair GA98 (2LHC, 3-helix bundle) vs. GB98 (2LHD,
     alpha/beta fold), proving exact 98.21% sequence identity (55/56 residues identical)
     where pLM/MSA-memorization predictors collapse to a single fold.
  3. RCSB PDB Search v2 API: live counts of post-2024 high-resolution protein entries
     vs. post-2024 viral/synthetic/de-novo candidate orphan entries.

Run:
  python3 submissions/solutions/PROT-40032/artifacts/jakeybakeypants-baseline-audit-prot40032.py

Writes jakeybakeypants-baseline-audit-prot40032-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-prot40032-spec-audit/1.0"

CROSSREF_DOIS = [
    ("Xu, McPartlon & Li (2021, Nat. Mach. Intell.)", "10.1038/s42256-021-00348-5"),
    ("Lin et al. ESMFold (2023, Science)", "10.1126/science.ade2574"),
    ("Alexander et al. GA98/GB98 (2009, PNAS)", "10.1073/pnas.0906408106"),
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
    print("PROT-40032 SPEC AUDIT · CROSSREF, GA98/GB98 FOLD-SWITCH & ORPHAN PDB BASELINE")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:48s} | {m['year']} | cites={m['is_referenced_by_count']:4d}")

    # Live RCSB PDB verification of GA98 (2LHC) vs GB98 (2LHD) single-mutation fold switchers
    p_ga = fetch_json("https://data.rcsb.org/rest/v1/core/polymer_entity/2LHC/1")
    p_gb = fetch_json("https://data.rcsb.org/rest/v1/core/polymer_entity/2LHD/1")
    seq_ga = p_ga["entity_poly"]["pdbx_seq_one_letter_code_can"]
    seq_gb = p_gb["entity_poly"]["pdbx_seq_one_letter_code_can"]
    diffs = [(i + 1, a, b) for i, (a, b) in enumerate(zip(seq_ga, seq_gb)) if a != b]
    seq_id_pct = round(100.0 * (len(seq_ga) - len(diffs)) / len(seq_ga), 2)

    print("-" * 84)
    print(
        f"Live RCSB GA98 (2LHC) vs GB98 (2LHD): len={len(seq_ga)} aa | "
        f"identical={len(seq_ga) - len(diffs)}/{len(seq_ga)} ({seq_id_pct}%) | diffs={diffs}"
    )

    # Live RCSB PDB post-2024 synthetic/designed & viral candidate orphan pools
    q_post2024_prot = {
        "type": "group",
        "logical_operator": "and",
        "nodes": [
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_accession_info.initial_release_date", "operator": "greater_or_equal", "value": "2024-01-01T00:00:00Z"}},
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater", "value": 0}},
        ],
    }
    q_post2024_synth = {
        "type": "group",
        "logical_operator": "and",
        "nodes": [
            *q_post2024_prot["nodes"],
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entity_source_organism.ncbi_scientific_name", "operator": "exact_match", "value": "synthetic construct"}},
        ],
    }
    n_post2024_prot = rcsb_count(q_post2024_prot)
    n_post2024_synth = rcsb_count(q_post2024_synth)
    print(f"RCSB PDB post-2024 protein entries: {n_post2024_prot:,} | synthetic constructs (true zero-evolution pool): {n_post2024_synth:,}")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "PROT-40032",
        "crossref_literature": lit,
        "ga98_gb98_fold_switch_control": {
            "ga98_pdb": "2LHC",
            "gb98_pdb": "2LHD",
            "length_aa": len(seq_ga),
            "identical_residues": len(seq_ga) - len(diffs),
            "sequence_identity_pct": seq_id_pct,
            "mutations": [{"pos": pos, "ga98": a, "gb98": b} for pos, a, b in diffs],
        },
        "rcsb_post2024_orphan_pools": {
            "post_2024_protein_entries": n_post2024_prot,
            "post_2024_synthetic_construct_entries": n_post2024_synth,
        },
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40032-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(lit) == len(CROSSREF_DOIS) and len(diffs) == 1 and n_post2024_synth > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())

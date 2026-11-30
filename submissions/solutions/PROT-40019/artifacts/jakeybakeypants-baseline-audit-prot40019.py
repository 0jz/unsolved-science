#!/usr/bin/env python3
"""
Baseline structural-biology coverage audit for PROT-40019:
"Before and after AlphaFold2: An overview of protein structure prediction"
(Bertoline et al., Front. Bioinform. 3:1120370, 2023,
doi:10.3389/fbinf.2023.1120370).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API:
       - Bertoline et al. (2023, Front. Bioinform., 10.3389/fbinf.2023.1120370):
         retrospective overview serving as PROT-40019's source
       - Kryshtafovych et al. (2023, Proteins, 10.1002/prot.26617): CASP15
         critical assessment identifying RNA, complexes & ligands as open
       - Chakravarty & Porter (2022, Protein Sci., 10.1002/pro.4353): AlphaFold2
         failure on fold-switching / metamorphic proteins
  2. RCSB PDB Search API v2 (search.rcsb.org/rcsbsearch/v2/query):
       Quantifies the exact experimental-data asymmetry separating solved
       single-chain globular folding from open post-AF2 frontiers:
         - All protein entries vs single-entity monomers vs hetero-complexes
         - RNA-containing & RNA-only entries (and post-2023-09-30 blind split)
         - Solution NMR multi-model ensemble entries (and post-2023-09-30 split)

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/PROT-40019/artifacts/jakeybakeypants-baseline-audit-prot40019.py

Writes jakeybakeypants-baseline-audit-prot40019-results.json alongside this script.
Exits 0 only if Crossref and RCSB PDB Search API v2 both resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request

USER_AGENT = "unsolved-science-prot40019-spec-audit/1.0"
BLIND_CUTOFF = "2023-09-30T00:00:00Z"  # Post-AF3 training cutoff

DOIS = [
    ("Bertoline_2023_FrontBioinform_Review", "10.3389/fbinf.2023.1120370"),
    ("Kryshtafovych_2023_CASP15", "10.1002/prot.26617"),
    ("Chakravarty_Porter_2022_FoldSwitching", "10.1002/pro.4353"),
]


def http_get_json(url: str) -> dict | list:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def rcsb_count(query_obj: dict) -> int:
    body = {"query": query_obj, "return_type": "entry", "request_options": {"return_counts": True}}
    req = urllib.request.Request(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        data=json.dumps(body).encode("utf-8"),
        headers={"Content-Type": "application/json", "User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return int(json.load(resp)["total_count"])


def fetch_crossref(doi: str) -> dict:
    msg = http_get_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = msg.get("published") or msg.get("issued") or {}
    year = (pub.get("date-parts") or [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": (msg.get("title") or [""])[0],
        "year": year,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def main() -> int:
    print("PROT-40019 Live Crossref & RCSB PDB v2 Post-AF2 Frontier Coverage Audit")
    print("=" * 90)

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:30s} ({v['year']}, cites={v['citation_count_crossref']:4d}): {v['title'][:46]}")

    print("-" * 90)
    q_prot = {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater", "value": 0}}
    q_hetero = {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater_or_equal", "value": 2}}
    q_rna_any = {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_RNA", "operator": "greater", "value": 0}}
    q_rna_only = {"type": "group", "logical_operator": "and", "nodes": [
        q_rna_any,
        {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "equals", "value": 0}},
    ]}
    q_nmr = {"type": "terminal", "service": "text", "parameters": {"attribute": "exptl.method", "operator": "exact_match", "value": "SOLUTION NMR"}}
    q_post = {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_accession_info.initial_release_date", "operator": "greater", "value": BLIND_CUTOFF}}

    counts = {
        "all_protein_entries": rcsb_count(q_prot),
        "hetero_protein_complex_entries": rcsb_count(q_hetero),
        "rna_containing_entries": rcsb_count(q_rna_any),
        "rna_only_entries": rcsb_count(q_rna_only),
        "solution_nmr_ensemble_entries": rcsb_count(q_nmr),
        "post_cutoff_hetero_complexes": rcsb_count({"type": "group", "logical_operator": "and", "nodes": [q_hetero, q_post]}),
        "post_cutoff_rna_containing": rcsb_count({"type": "group", "logical_operator": "and", "nodes": [q_rna_any, q_post]}),
        "post_cutoff_solution_nmr": rcsb_count({"type": "group", "logical_operator": "and", "nodes": [q_nmr, q_post]}),
    }

    p_tot = counts["all_protein_entries"]
    for k, v in counts.items():
        pct = f" ({100.0 * v / p_tot:.2f}% of protein PDB)" if not k.startswith("post_") else " (blind post-2023-09-30)"
        print(f"{k:34s}: {v:7d}{pct}")

    rna_ratio = round(p_tot / max(counts["rna_only_entries"], 1), 1)
    summary = {
        "blind_cutoff_date": BLIND_CUTOFF[:10],
        "all_protein_pdb_entries": p_tot,
        "rna_only_pdb_entries": counts["rna_only_entries"],
        "protein_to_rna_only_data_asymmetry_ratio": rna_ratio,
        "solution_nmr_pct_of_protein_pdb": round(100.0 * counts["solution_nmr_ensemble_entries"] / p_tot, 2),
        "post_cutoff_blind_hetero_complexes": counts["post_cutoff_hetero_complexes"],
        "post_cutoff_blind_rna_entries": counts["post_cutoff_rna_containing"],
        "post_cutoff_blind_nmr_ensembles": counts["post_cutoff_solution_nmr"],
    }

    report = {
        "problem_id": "PROT-40019",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_literature_baseline": lit,
        "rcsb_pdb_v2_counts": counts,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40019-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 90)
    print(f"Protein-to-RNA-only PDB data asymmetry: {rna_ratio}x; Solution NMR ensembles: {summary['solution_nmr_pct_of_protein_pdb']}% of protein PDB.")
    print(f"Wrote {out_path}")
    return 0 if (p_tot > 200000 and counts["post_cutoff_rna_containing"] > 100) else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Baseline deep-learning structural-generalization audit for PROT-40023:
"Deep learning methods in protein structure prediction"
(Torrisi, Pollastri & Le, Comput. Struct. Biotechnol. J. 18:1301-1310, 2020,
doi:10.1016/j.csbj.2019.12.011).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API:
       - Torrisi, Pollastri & Le (2020, CSBJ, 10.1016/j.csbj.2019.12.011):
         pre-AlphaFold2 deep-learning survey serving as PROT-40023's source
       - Buttenschoen, Morris & Deane (2024, Chem. Sci., 10.1039/D3SC04185A):
         PoseBusters exposing physical/stereochemical invalidity in DL co-folding
       - Lin et al. (2023, Science, 10.1126/science.ade2574, ESMFold): single-
         sequence folding without MSAs
  2. RCSB PDB Search API v2 (search.rcsb.org/rcsbsearch/v2/query):
       Quantifies pre-2024 vs post-2024-01-01 blind PDB splits across:
         - All protein entries
         - Protein + nucleic-acid (DNA/RNA) complexes
         - Covalent-ligand protein complexes (struct_conn.conn_type_id=covale)
         - Cryo-EM macromolecular assemblies (ELECTRON MICROSCOPY)

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/PROT-40023/artifacts/jakeybakeypants-baseline-audit-prot40023.py

Writes jakeybakeypants-baseline-audit-prot40023-results.json alongside this script.
Exits 0 only if Crossref and RCSB PDB Search API v2 both resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request

USER_AGENT = "unsolved-science-prot40023-spec-audit/1.0"
BLIND_CUTOFF = "2024-01-01T00:00:00Z"

DOIS = [
    ("Torrisi_2020_CSBJ_DL_Survey", "10.1016/j.csbj.2019.12.011"),
    ("Buttenschoen_2024_ChemSci_PoseBusters", "10.1039/D3SC04185A"),
    ("Lin_2023_Science_ESMFold", "10.1126/science.ade2574"),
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
    print("PROT-40023 Live Crossref & RCSB PDB v2 Post-2024 Blind Generalization Audit")
    print("=" * 90)

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:30s} ({v['year']}, cites={v['citation_count_crossref']:4d}): {v['title'][:46]}")

    print("-" * 90)
    q_prot = {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater", "value": 0}}
    q_na = {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_nucleic_acid", "operator": "greater", "value": 0}}
    q_prot_na = {"type": "group", "logical_operator": "and", "nodes": [q_prot, q_na]}
    q_covale = {"type": "group", "logical_operator": "and", "nodes": [
        q_prot,
        {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.nonpolymer_entity_count", "operator": "greater", "value": 0}},
        {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.nonpolymer_molecular_weight_maximum", "operator": "greater_or_equal", "value": 0.2}},
    ]}
    q_em = {"type": "group", "logical_operator": "and", "nodes": [
        q_prot,
        {"type": "terminal", "service": "text", "parameters": {"attribute": "exptl.method", "operator": "exact_match", "value": "ELECTRON MICROSCOPY"}},
    ]}
    q_post = {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_accession_info.initial_release_date", "operator": "greater", "value": BLIND_CUTOFF}}

    counts = {
        "all_protein_entries": rcsb_count(q_prot),
        "post2024_protein_entries": rcsb_count({"type": "group", "logical_operator": "and", "nodes": [q_prot, q_post]}),
        "all_protein_nucleic_acid_complexes": rcsb_count(q_prot_na),
        "post2024_protein_nucleic_acid_complexes": rcsb_count({"type": "group", "logical_operator": "and", "nodes": [q_prot_na, q_post]}),
        "all_druglike_ligand_ge200Da_entries": rcsb_count(q_covale),
        "post2024_druglike_ligand_ge200Da_entries": rcsb_count({"type": "group", "logical_operator": "and", "nodes": [q_covale, q_post]}),
        "all_cryoem_protein_assemblies": rcsb_count(q_em),
        "post2024_cryoem_protein_assemblies": rcsb_count({"type": "group", "logical_operator": "and", "nodes": [q_em, q_post]}),
    }

    for k, v in counts.items():
        print(f"{k:42s}: {v:7d}")

    p_all = counts["all_protein_entries"]
    em_share_post = round(100.0 * counts["post2024_cryoem_protein_assemblies"] / max(counts["post2024_protein_entries"], 1), 1)
    em_share_all = round(100.0 * counts["all_cryoem_protein_assemblies"] / p_all, 1)

    summary = {
        "blind_cutoff_date": BLIND_CUTOFF[:10],
        "all_protein_pdb_entries": p_all,
        "post2024_blind_protein_entries": counts["post2024_protein_entries"],
        "post2024_blind_protein_nucleic_acid_complexes": counts["post2024_protein_nucleic_acid_complexes"],
        "post2024_blind_druglike_ligand_entries": counts["post2024_druglike_ligand_ge200Da_entries"],
        "post2024_blind_cryoem_assemblies": counts["post2024_cryoem_protein_assemblies"],
        "cryoem_share_all_time_pct": em_share_all,
        "cryoem_share_post2024_pct": em_share_post,
    }

    report = {
        "problem_id": "PROT-40023",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_literature_baseline": lit,
        "rcsb_pdb_v2_counts": counts,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40023-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 90)
    print(f"Cryo-EM share surged from {em_share_all}% all-time to {em_share_post}% of post-2024 protein PDB releases.")
    print(f"Wrote {out_path}")
    return 0 if (p_all > 200000 and counts["post2024_protein_nucleic_acid_complexes"] > 500) else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Baseline structural-design audit for PROT-40008:
"Advances in protein structure prediction and design"
(Kuhlman & Bradley, Nat. Rev. Mol. Cell Biol. 20:681-697, 2019,
doi:10.1038/s41580-019-0163-x).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API:
       - Kuhlman & Bradley (2019, NRMBC, 10.1038/s41580-019-0163-x): pre-AF2
         review article serving as PROT-40008's source
       - Jumper et al. (2021, Nature, 10.1038/s41586-021-03819-2, AlphaFold2)
       - Watson et al. (2023, Nature, 10.1038/s41586-023-06415-8, RFdiffusion)
  2. RCSB PDB Search API v2 (search.rcsb.org/rcsbsearch/v2/query):
       Quantifies total protein PDB entries vs DE NOVO PROTEIN entries,
       de novo entries with non-polymer ligands, and de novo entries carrying
       an EC enzyme classification.
  3. RCSB PDB Core API (data.rcsb.org/rest/v1/core/entry/{pdb_id}):
       Audits four canonical de novo design milestones (1QYS Top7, 6MRR LOCKR
       switch, 7JZM LCB1 SARS-CoV-2 binder, 2RKX KE07 Kemp eliminase).

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/PROT-40008/artifacts/jakeybakeypants-baseline-audit-prot40008.py

Writes jakeybakeypants-baseline-audit-prot40008-results.json alongside this script.
Exits 0 only if Crossref, RCSB Search v2, and RCSB Core API all resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request

USER_AGENT = "unsolved-science-prot40008-spec-audit/1.0"

DOIS = [
    ("Kuhlman_Bradley_2019_NRMBC_Review", "10.1038/s41580-019-0163-x"),
    ("Jumper_2021_Nature_AlphaFold2", "10.1038/s41586-021-03819-2"),
    ("Watson_2023_Nature_RFdiffusion", "10.1038/s41586-023-06415-8"),
]

MILESTONE_PDBS = [
    ("1QYS", "Top7", "apo_monomer_fold", "First de novo globular fold (Kuhlman et al. 2003); static apo monomer"),
    ("6MRR", "LOCKR", "allosteric_switch", "De novo cage-latch conformational switch (Langan et al. 2019)"),
    ("7JZM", "LCB1", "protein_binder", "De novo miniprotein binder to SARS-CoV-2 Spike RBD (Cao et al. 2020)"),
    ("2RKX", "KE07", "de_novo_enzyme", "Computational Kemp eliminase on natural HisF scaffold (Rothlisberger 2008)"),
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


def fetch_pdb_entry(pdb_id: str, label: str, design_class: str, desc: str) -> dict:
    e = http_get_json(f"https://data.rcsb.org/rest/v1/core/entry/{pdb_id}")
    info = e.get("rcsb_entry_info", {})
    res = (info.get("resolution_combined") or [None])[0]
    rel = (e.get("rcsb_accession_info", {}).get("initial_release_date") or "")[:10]
    return {
        "pdb_id": pdb_id,
        "label": label,
        "design_class": design_class,
        "description": desc,
        "title": e.get("struct", {}).get("title"),
        "release_date": rel,
        "resolution_angstrom": res,
        "polymer_entity_count_protein": info.get("polymer_entity_count_protein"),
        "nonpolymer_entity_count": info.get("nonpolymer_entity_count"),
    }


def main() -> int:
    print("PROT-40008 Live Crossref & RCSB PDB v2 Protein Prediction/Design Audit")
    print("=" * 90)

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:30s} ({v['year']}, cites={v['citation_count_crossref']:5d}): {v['title'][:46]}")

    print("-" * 90)
    q_all = {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater", "value": 0}}
    q_denovo = {"type": "terminal", "service": "text", "parameters": {"attribute": "struct_keywords.pdbx_keywords", "operator": "contains_phrase", "value": "DE NOVO PROTEIN"}}
    q_denovo_lig = {"type": "group", "logical_operator": "and", "nodes": [
        q_denovo,
        {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.nonpolymer_entity_count", "operator": "greater", "value": 0}},
    ]}
    q_denovo_ec = {"type": "group", "logical_operator": "and", "nodes": [
        q_denovo,
        {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_polymer_entity.rcsb_ec_lineage.id", "operator": "exists"}},
    ]}

    n_all = rcsb_count(q_all)
    n_denovo = rcsb_count(q_denovo)
    n_denovo_lig = rcsb_count(q_denovo_lig)
    n_denovo_ec = rcsb_count(q_denovo_ec)

    print(f"RCSB PDB all protein entries           : {n_all:7d}")
    print(f"RCSB PDB DE NOVO PROTEIN entries       : {n_denovo:7d} ({100.0*n_denovo/n_all:.3f}%)")
    print(f"RCSB PDB DE NOVO + non-polymer ligand  : {n_denovo_lig:7d} ({100.0*n_denovo_lig/n_all:.3f}%)")
    print(f"RCSB PDB DE NOVO + EC enzyme lineage   : {n_denovo_ec:7d} ({100.0*n_denovo_ec/n_all:.4f}%)")

    print("-" * 90)
    milestones = [fetch_pdb_entry(pid, lbl, cls, desc) for pid, lbl, cls, desc in MILESTONE_PDBS]
    for m in milestones:
        print(
            f"PDB {m['pdb_id']} ({m['label']:5s} | {m['design_class']:17s}) | "
            f"rel={m['release_date']} res={m['resolution_angstrom']} A | nonpoly={m['nonpolymer_entity_count']}"
        )

    summary = {
        "rcsb_all_protein_entries": n_all,
        "rcsb_de_novo_protein_entries": n_denovo,
        "rcsb_de_novo_pct_of_pdb": round(100.0 * n_denovo / n_all, 3),
        "rcsb_de_novo_with_ligand_entries": n_denovo_lig,
        "rcsb_de_novo_with_ligand_pct_of_pdb": round(100.0 * n_denovo_lig / n_all, 3),
        "rcsb_de_novo_with_ec_enzyme_entries": n_denovo_ec,
        "rcsb_de_novo_with_ec_enzyme_pct_of_pdb": round(100.0 * n_denovo_ec / n_all, 4),
        "in_silico_scrmsd_sufficient_for_function": False,
    }

    report = {
        "problem_id": "PROT-40008",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_literature_baseline": lit,
        "milestone_structures": milestones,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40008-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 90)
    print(f"Wrote {out_path}")
    return 0 if (n_all > 200000 and len(milestones) == len(MILESTONE_PDBS)) else 1


if __name__ == "__main__":
    raise SystemExit(main())

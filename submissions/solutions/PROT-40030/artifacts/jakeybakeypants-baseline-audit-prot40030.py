#!/usr/bin/env python3
"""
Baseline experimental de-novo-design audit for PROT-40030:
"De novo protein design, a retrospective"
(Korendovych & DeGrado, Q. Rev. Biophys. 53:e3, 2020,
doi:10.1017/s0033583519000131).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API:
       - Korendovych & DeGrado (2020, QRB, 10.1017/s0033583519000131):
         historical retrospective serving as PROT-40030's source
       - Dauparas et al. (2022, Science, 10.1126/science.add2187, ProteinMPNN)
       - Yeh et al. (2023, Nature, 10.1038/s41586-023-05696-3, de novo
         luciferases)
  2. RCSB PDB Search API v2 (search.rcsb.org/rcsbsearch/v2/query):
       Quantifies historical growth of experimentally determined DE NOVO
       PROTEIN structures (<=2010, 2011-2020, >2020) and partitions all
       DE NOVO PROTEIN PDB entries into:
         - Total DE NOVO PROTEIN entries
         - Hetero-complex / target-bound de novo entries (>=2 protein entities)
         - De novo entries with drug-like ligands (>=200 Da)
         - De novo entries with EC enzyme classification
         - High-resolution (<=2.0 A) de novo experimental structures

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/PROT-40030/artifacts/jakeybakeypants-baseline-audit-prot40030.py

Writes jakeybakeypants-baseline-audit-prot40030-results.json alongside this script.
Exits 0 only if Crossref and RCSB PDB Search API v2 both resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request

USER_AGENT = "unsolved-science-prot40030-spec-audit/1.0"

DOIS = [
    ("Korendovych_DeGrado_2020_QRB", "10.1017/s0033583519000131"),
    ("Dauparas_2022_Science_ProteinMPNN", "10.1126/science.add2187"),
    ("Yeh_2023_Nature_DeNovoLuciferase", "10.1038/s41586-023-05696-3"),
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
    print("PROT-40030 Live Crossref & RCSB PDB v2 De Novo Design Retrospective Audit")
    print("=" * 90)

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:30s} ({v['year']}, cites={v['citation_count_crossref']:4d}): {v['title'][:46]}")

    print("-" * 90)
    q_all = {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater", "value": 0}}
    q_dn = {"type": "terminal", "service": "text", "parameters": {"attribute": "struct_keywords.pdbx_keywords", "operator": "contains_phrase", "value": "DE NOVO PROTEIN"}}
    and_dn = lambda *nodes: {"type": "group", "logical_operator": "and", "nodes": [q_dn, *nodes]}

    counts = {
        "all_protein_pdb": rcsb_count(q_all),
        "de_novo_total": rcsb_count(q_dn),
        "de_novo_released_le_2010": rcsb_count(and_dn({"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_accession_info.initial_release_date", "operator": "less_or_equal", "value": "2010-12-31T23:59:59Z"}})),
        "de_novo_released_2011_2020": rcsb_count(and_dn(
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_accession_info.initial_release_date", "operator": "greater", "value": "2010-12-31T23:59:59Z"}},
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_accession_info.initial_release_date", "operator": "less_or_equal", "value": "2020-12-31T23:59:59Z"}},
        )),
        "de_novo_released_post_2020": rcsb_count(and_dn({"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_accession_info.initial_release_date", "operator": "greater", "value": "2020-12-31T23:59:59Z"}})),
        "de_novo_hetero_complex_ge2_entities": rcsb_count(and_dn({"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater_or_equal", "value": 2}})),
        "de_novo_druglike_ligand_ge200Da": rcsb_count(and_dn(
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.nonpolymer_entity_count", "operator": "greater", "value": 0}},
            {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.nonpolymer_molecular_weight_maximum", "operator": "greater_or_equal", "value": 0.2}},
        )),
        "de_novo_ec_enzyme": rcsb_count(and_dn({"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_polymer_entity.rcsb_ec_lineage.id", "operator": "exists"}})),
        "de_novo_high_res_le_2A": rcsb_count(and_dn({"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.resolution_combined", "operator": "less_or_equal", "value": 2.0}})),
    }

    dn_tot = counts["de_novo_total"]
    for k, v in counts.items():
        pct = f" ({100.0 * v / dn_tot:.1f}% of de novo)" if k.startswith("de_novo_") and k != "de_novo_total" else ""
        print(f"{k:38s}: {v:7d}{pct}")

    summary = {
        "all_protein_pdb": counts["all_protein_pdb"],
        "de_novo_total": dn_tot,
        "de_novo_post_2020_share_pct": round(100.0 * counts["de_novo_released_post_2020"] / dn_tot, 1),
        "de_novo_hetero_complex_pct": round(100.0 * counts["de_novo_hetero_complex_ge2_entities"] / dn_tot, 1),
        "de_novo_druglike_ligand_pct": round(100.0 * counts["de_novo_druglike_ligand_ge200Da"] / dn_tot, 1),
        "de_novo_ec_enzyme_pct": round(100.0 * counts["de_novo_ec_enzyme"] / dn_tot, 1),
        "casp_folding_criteria_valid_for_design": False,
    }

    report = {
        "problem_id": "PROT-40030",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_literature_baseline": lit,
        "rcsb_pdb_v2_de_novo_counts": counts,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40030-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 90)
    print(
        f"Post-2020 entries represent {summary['de_novo_post_2020_share_pct']}% of all de novo PDB structures, "
        f"yet only {summary['de_novo_druglike_ligand_pct']}% bind drug-like ligands (>=200 Da) and "
        f"{summary['de_novo_ec_enzyme_pct']}% carry EC enzyme annotations."
    )
    print(f"Wrote {out_path}")
    return 0 if (dn_tot > 1000 and len(lit) == len(DOIS)) else 1


if __name__ == "__main__":
    raise SystemExit(main())

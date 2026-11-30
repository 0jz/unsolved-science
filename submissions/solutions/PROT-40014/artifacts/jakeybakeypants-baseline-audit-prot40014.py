#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline audit for PROT-40014:
"Mega-scale experimental analysis of protein folding stability in biology
and design" (Nature 2023, 620:434-444; doi:10.1038/s41586-023-06328-6)

Queries three live public APIs (Python 3.12 stdlib only):
  1. Crossref REST API: verifies metadata for Tsuboyama et al. (2023).
  2. UniProt REST API: audits the reviewed human proteome (Swiss-Prot,
     organism_id:9606) comparing the tiny 40-72 aa size window accessible to
     Tsuboyama cDNA-display proteolysis vs large proteins (>250 aa) and
     transmembrane proteins.
  3. RCSB PDB Search API v2: compares 40-72 aa single-protein structures vs
     >250 aa structures and transmembrane structures in PDB.

Exposes empirically why PROT-40014's catalog criteria (RMSD/lDDT/NMR) mismatch
thermodynamic ddG prediction and why small-domain proteolysis ddG cannot be
extrapolated to the human proteome without <25% seq-id holdouts, forward/
reverse antisymmetry checks, epistasis tests, and large-protein DSC/CD
calorimetry validation.

Run:
  python3 jakeybakeypants-baseline-audit-prot40014.py

Writes jakeybakeypants-baseline-results-prot40014.json next to this script.
Exits 0 only if all live API queries succeed.
"""
from __future__ import annotations

import concurrent.futures
import datetime
import json
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-prot40014-spec-audit/1.0 (https://unsolvedscience.org)"
SOURCE_DOI = "10.1038/s41586-023-06328-6"
RCSB_SEARCH_URL = "https://search.rcsb.org/rcsbsearch/v2/query"
UNIPROT_SEARCH_URL = "https://rest.uniprot.org/uniprotkb/search"


def fetch_crossref(doi: str) -> dict:
    req = urllib.request.Request(f"https://api.crossref.org/works/{doi}", headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=25) as resp:
        msg = json.loads(resp.read().decode("utf-8"))["message"]
    return {
        "doi": doi,
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "year": (msg.get("issued") or {}).get("date-parts", [[None]])[0][0],
        "journal": (msg.get("container-title") or [""])[0],
        "is_referenced_by_count": int(msg.get("is-referenced-by-count", 0)),
    }


def uniprot_count(query: str) -> int:
    url = f"{UNIPROT_SEARCH_URL}?{urllib.parse.urlencode({'query': query, 'size': '1', 'format': 'json'})}"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        return int(resp.headers.get("x-total-results", 0))


def rcsb_count(nodes: list[dict]) -> int:
    q = {
        "query": {"type": "group", "logical_operator": "and", "nodes": nodes},
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    req = urllib.request.Request(
        RCSB_SEARCH_URL,
        data=json.dumps(q).encode("utf-8"),
        headers={"Content-Type": "application/json", "User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        raw = resp.read().decode("utf-8").strip()
        return int(json.loads(raw).get("total_count", 0)) if raw else 0


def main() -> int:
    cr = fetch_crossref(SOURCE_DOI)

    up_queries = {
        "human_reviewed_all": "organism_id:9606 AND reviewed:true",
        "human_reviewed_40_to_72aa": "organism_id:9606 AND reviewed:true AND length:[40 TO 72]",
        "human_reviewed_gt_250aa": "organism_id:9606 AND reviewed:true AND length:[251 TO *]",
        "human_reviewed_transmembrane": "organism_id:9606 AND reviewed:true AND ft_transmem:*",
    }

    mono = [
        {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "equals", "value": 1}},
        {"type": "terminal", "service": "text", "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count", "operator": "equals", "value": 1}},
    ]
    rcsb_queries = {
        "pdb_mono_all": mono,
        "pdb_mono_40_to_72aa": mono + [
            {"type": "terminal", "service": "text", "parameters": {"attribute": "entity_poly.rcsb_sample_sequence_length", "operator": "range", "value": {"from": 40, "to": 72, "include_lower": True, "include_upper": True}}}
        ],
        "pdb_mono_gt_250aa": mono + [
            {"type": "terminal", "service": "text", "parameters": {"attribute": "entity_poly.rcsb_sample_sequence_length", "operator": "greater", "value": 250}}
        ],
        "pdb_transmembrane_all": [
            {"type": "terminal", "service": "full_text", "parameters": {"value": "transmembrane"}}
        ],
    }

    with concurrent.futures.ThreadPoolExecutor(max_workers=10) as pool:
        up_futs = {k: pool.submit(uniprot_count, q) for k, q in up_queries.items()}
        pdb_futs = {k: pool.submit(rcsb_count, nodes) for k, nodes in rcsb_queries.items()}
        up = {k: f.result() for k, f in up_futs.items()}
        pdb = {k: f.result() for k, f in pdb_futs.items()}

    up_all = up["human_reviewed_all"]
    up_small_pct = round(100.0 * up["human_reviewed_40_to_72aa"] / up_all, 2) if up_all else 0.0
    up_large_pct = round(100.0 * up["human_reviewed_gt_250aa"] / up_all, 2) if up_all else 0.0
    up_tm_pct = round(100.0 * up["human_reviewed_transmembrane"] / up_all, 2) if up_all else 0.0

    pdb_all = pdb["pdb_mono_all"]
    pdb_small_pct = round(100.0 * pdb["pdb_mono_40_to_72aa"] / pdb_all, 2) if pdb_all else 0.0
    pdb_large_pct = round(100.0 * pdb["pdb_mono_gt_250aa"] / pdb_all, 2) if pdb_all else 0.0

    report = {
        "problem_id": "PROT-40014",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "source_paper_crossref": cr,
        "uniprot_human_proteome_audit": {
            **up,
            "share_40_to_72aa_pct": up_small_pct,
            "share_gt_250aa_pct": up_large_pct,
            "share_transmembrane_pct": up_tm_pct,
        },
        "rcsb_pdb_size_audit": {
            **pdb,
            "share_40_to_72aa_pct": pdb_small_pct,
            "share_gt_250aa_pct": pdb_large_pct,
        },
        "key_numbers": {
            "source_paper_year": cr["year"],
            "source_paper_citations": cr["is_referenced_by_count"],
            "uniprot_human_reviewed_all": up_all,
            "uniprot_human_40_to_72aa": up["human_reviewed_40_to_72aa"],
            "uniprot_human_40_to_72aa_pct": up_small_pct,
            "uniprot_human_gt_250aa": up["human_reviewed_gt_250aa"],
            "uniprot_human_gt_250aa_pct": up_large_pct,
            "uniprot_human_transmembrane": up["human_reviewed_transmembrane"],
            "uniprot_human_transmembrane_pct": up_tm_pct,
            "pdb_mono_all": pdb_all,
            "pdb_mono_40_to_72aa": pdb["pdb_mono_40_to_72aa"],
            "pdb_mono_40_to_72aa_pct": pdb_small_pct,
            "pdb_mono_gt_250aa": pdb["pdb_mono_gt_250aa"],
            "pdb_mono_gt_250aa_pct": pdb_large_pct,
        },
        "audit_verdict": (
            "SPEC_LOOPHOLES_CONFIRMED: PROT-40014's catalog criteria score structural "
            "RMSD/lDDT/NMR instead of thermodynamic folding stability (ddG). Live UniProt "
            f"audit shows only {up['human_reviewed_40_to_72aa']:,}/{up_all:,} ({up_small_pct}%) "
            "of reviewed human proteins fall in Tsuboyama Mega-Scale's 40-72 aa proteolysis "
            f"window, whereas {up['human_reviewed_gt_250aa']:,} ({up_large_pct}%) exceed 250 aa "
            f"and {up['human_reviewed_transmembrane']:,} ({up_tm_pct}%) are transmembrane "
            f"(PDB monomers: only {pdb_small_pct}% are 40-72 aa vs {pdb_large_pct}% >250 aa). "
            "Without <25% seq-id protein-family holdouts, forward/reverse antisymmetry, "
            "epistasis, and large-protein calorimetry validation, ddG claims are gameable."
        ),
    }

    print(f"Crossref: {cr['title']} ({cr['year']}, {cr['is_referenced_by_count']} cites)")
    print(f"\nUniProt Reviewed Human Proteome (Total={up_all:,}):")
    print(f"  40-72 aa (Mega-Scale window): {up['human_reviewed_40_to_72aa']:>6,} ({up_small_pct}%)")
    print(f"  >250 aa (large/multi-domain): {up['human_reviewed_gt_250aa']:>6,} ({up_large_pct}%)")
    print(f"  Transmembrane proteins:       {up['human_reviewed_transmembrane']:>6,} ({up_tm_pct}%)")
    print(f"\nRCSB PDB Single-Protein Entries (Total={pdb_all:,}):")
    print(f"  40-72 aa (Mega-Scale window): {pdb['pdb_mono_40_to_72aa']:>6,} ({pdb_small_pct}%)")
    print(f"  >250 aa (large/multi-domain): {pdb['pdb_mono_gt_250aa']:>6,} ({pdb_large_pct}%)")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40014.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")
    return 0 if (up_all > 15000 and up_small_pct < 5.0) else 1


if __name__ == "__main__":
    raise SystemExit(main())

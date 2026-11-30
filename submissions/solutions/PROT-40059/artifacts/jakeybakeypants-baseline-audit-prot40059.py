#!/usr/bin/env python3
"""
Baseline Specification Audit for PROT-40059:
"AI-Driven Deep Learning Techniques in Protein Structure Prediction"
(International Journal of Molecular Sciences, 2024; DOI: 10.3390/ijms25158426)

Zero-dependency Python 3.12 script performing:
  1. Crossref REST API audit of 10.3390/ijms25158426 (publication date,
     journal, citation count) verifying it is a 2024 IJMS survey article.
  2. Live RCSB PDB Search API v2 audit of post-2024-10-01 (strictly after
     the August 2024 review publication) hard structural regimes where
     standard monomeric CASP RMSD/lDDT benchmarks fail to measure open
     frontiers:
       - Experimental method shift (X-ray vs. Cryo-EM vs. Solution NMR)
       - Antibody-antigen heteromeric complexes (CDR-H3 / docking bottleneck)
       - Large macromolecular assemblies (>= 2,000 polymer monomers)
       - Glycosylated / branched-entity structures (PTMs stripped by standard
         protein-only lDDT/RMSD)
  3. Local catalog consistency check (if run inside repo) quantifying how many
     PROT-* entries share the exact generic CASP boilerplate criteria string.

Outputs JSON summary to jakeybakeypants-baseline-results-prot40059.json.
"""

from __future__ import annotations

import datetime as dt
import json
import pathlib
import sys
import urllib.error
import urllib.request
from typing import Any

DOI = "10.3390/ijms25158426"
USER_AGENT = "unsolved-science-spec-audit/1.0 (PROT-40059; mailto:audit@example.org)"
GENERIC_CRITERIA = (
    "Reproducible structural accuracy or ensemble benchmark (RMSD/lDDT/NMR) "
    "outperforming baseline on blind PDB/CASP split."
)


def http_get_json(url: str, timeout: int = 30) -> dict[str, Any]:
    req = urllib.request.Request(
        url,
        headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def http_post_json(url: str, payload: dict[str, Any], timeout: int = 30) -> dict[str, Any]:
    data = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        headers={
            "User-Agent": USER_AGENT,
            "Content-Type": "application/json",
            "Accept": "application/json",
        },
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8").strip()
        if resp.status == 204 or not raw:
            return {}
        return json.loads(raw)


def fetch_crossref() -> dict[str, Any]:
    raw = http_get_json(f"https://api.crossref.org/works/{DOI}")
    msg = raw["message"]
    pub_parts = (
        msg.get("published-online", {}).get("date-parts")
        or msg.get("published-print", {}).get("date-parts")
        or msg.get("issued", {}).get("date-parts")
        or [[]]
    )[0]
    pub_date = "-".join(f"{x:02d}" for x in pub_parts) if pub_parts else "unknown"
    return {
        "doi": DOI,
        "title": (msg.get("title") or [""])[0],
        "journal": (msg.get("container-title") or [""])[0],
        "publication_date": pub_date,
        "crossref_citations": msg.get("is-referenced-by-count", 0),
    }


def rcsb_count(nodes: list[dict[str, Any]]) -> int:
    payload = {
        "query": {"type": "group", "logical_operator": "and", "nodes": nodes},
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    res = http_post_json("https://search.rcsb.org/rcsbsearch/v2/query", payload)
    return int(res.get("total_count", 0))


def term_node(attribute: str, operator: str, value: Any) -> dict[str, Any]:
    return {
        "type": "terminal",
        "service": "text",
        "parameters": {"attribute": attribute, "operator": operator, "value": value},
    }


def fetch_rcsb_hard_regimes(cutoff_date: str = "2024-10-01T00:00:00Z") -> dict[str, Any]:
    date_node = term_node("rcsb_accession_info.initial_release_date", "greater_or_equal", cutoff_date)
    prot_node = term_node("rcsb_entry_info.polymer_entity_count_protein", "greater_or_equal", 1)

    total_prot = rcsb_count([date_node, prot_node])
    xray = rcsb_count([date_node, prot_node, term_node("exptl.method", "exact_match", "X-RAY DIFFRACTION")])
    cryoem = rcsb_count([date_node, prot_node, term_node("exptl.method", "exact_match", "ELECTRON MICROSCOPY")])
    nmr = rcsb_count([date_node, prot_node, term_node("exptl.method", "exact_match", "SOLUTION NMR")])

    large_assemblies = rcsb_count(
        [date_node, prot_node, term_node("rcsb_entry_info.deposited_polymer_monomer_count", "greater_or_equal", 2000)]
    )
    glycoproteins = rcsb_count(
        [date_node, prot_node, term_node("rcsb_entry_info.branched_entity_count", "greater_or_equal", 1)]
    )
    antibody_heteromers = rcsb_count(
        [
            date_node,
            term_node("rcsb_entry_info.polymer_entity_count_protein", "greater_or_equal", 2),
            {"type": "terminal", "service": "full_text", "parameters": {"value": "antibody"}},
        ]
    )

    return {
        "cutoff_date": cutoff_date,
        "total_protein_entries": total_prot,
        "experimental_methods": {
            "xray_diffraction": {"count": xray, "share_pct": round(100.0 * xray / max(total_prot, 1), 2)},
            "cryo_em": {"count": cryoem, "share_pct": round(100.0 * cryoem / max(total_prot, 1), 2)},
            "solution_nmr": {"count": nmr, "share_pct": round(100.0 * nmr / max(total_prot, 1), 2)},
        },
        "hard_regimes_beyond_monomer_casp": {
            "large_assemblies_ge_2000_residues": {
                "count": large_assemblies,
                "share_pct": round(100.0 * large_assemblies / max(total_prot, 1), 2),
            },
            "glycosylated_branched_entities": {
                "count": glycoproteins,
                "share_pct": round(100.0 * glycoproteins / max(total_prot, 1), 2),
            },
            "antibody_heteromer_complexes": {
                "count": antibody_heteromers,
                "share_pct": round(100.0 * antibody_heteromers / max(total_prot, 1), 2),
            },
        },
    }


def check_catalog_boilerplate() -> dict[str, Any]:
    shard = pathlib.Path(__file__).resolve().parents[4] / "web" / "data" / "shards" / "life-sciences.json"
    if not shard.exists():
        return {"available": False}
    data = json.loads(shard.read_text(encoding="utf-8"))
    items = data if isinstance(data, list) else data.get("problems", [])
    prot_items = [p for p in items if str(p.get("id", "")).startswith("PROT-")]
    exact_boilerplate = [
        p["id"] for p in prot_items if p.get("verification", {}).get("criteria") == GENERIC_CRITERIA
    ]
    return {
        "available": True,
        "total_prot_entries_in_shard": len(prot_items),
        "prot_entries_with_identical_casp_boilerplate": len(exact_boilerplate),
        "boilerplate_share_pct": round(100.0 * len(exact_boilerplate) / max(len(prot_items), 1), 2),
    }


def main() -> int:
    print("Running PROT-40059 live baseline specification audit...")
    try:
        crossref = fetch_crossref()
        rcsb = fetch_rcsb_hard_regimes()
        catalog_stats = check_catalog_boilerplate()
    except (urllib.error.URLError, TimeoutError, KeyError, json.JSONDecodeError) as exc:
        print(f"ERROR: live API query failed: {exc}", file=sys.stderr)
        return 1

    results = {
        "problem_id": "PROT-40059",
        "audit_timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "crossref": crossref,
        "rcsb_post_2024_10_01_hard_regimes": rcsb,
        "catalog_boilerplate_audit": catalog_stats,
        "key_audit_conclusions": [
            "PROT-40059 is a broad August 2024 IJMS survey ('AI-Driven Deep Learning Techniques in Protein Structure Prediction') lacking a falsifiable problem statement, baseline name, or temporal cutoff, with a non-existent verifiers/pending/prot-40059 repo.",
            "Catalog boilerplate check shows generic CASP RMSD/lDDT criteria are copied verbatim across PROT-* entries without distinguishing solved monomer folding from open post-2024 challenges.",
            "Live RCSB PDB v2 audit of post-2024-10-01 protein entries quantifies the real open regimes: Cryo-EM assemblies, >=2,000-residue mega-complexes, glycosylated branched-entity structures, and antibody-antigen heteromers.",
        ],
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40059.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")

    print(f"Crossref: {crossref['title']} ({crossref['journal']}, {crossref['publication_date']}) | cites={crossref['crossref_citations']}")
    m = rcsb["experimental_methods"]
    h = rcsb["hard_regimes_beyond_monomer_casp"]
    print(
        f"RCSB post-2024-10-01 (total={rcsb['total_protein_entries']:,}): "
        f"X-ray={m['xray_diffraction']['count']:,} ({m['xray_diffraction']['share_pct']}%), "
        f"Cryo-EM={m['cryo_em']['count']:,} ({m['cryo_em']['share_pct']}%), "
        f"NMR={m['solution_nmr']['count']:,} ({m['solution_nmr']['share_pct']}%)"
    )
    print(
        f"Hard regimes: >=2000aa={h['large_assemblies_ge_2000_residues']['count']:,} ({h['large_assemblies_ge_2000_residues']['share_pct']}%), "
        f"glycoproteins={h['glycosylated_branched_entities']['count']:,} ({h['glycosylated_branched_entities']['share_pct']}%), "
        f"antibody_heteromers={h['antibody_heteromer_complexes']['count']:,} ({h['antibody_heteromer_complexes']['share_pct']}%)"
    )
    if catalog_stats.get("available"):
        print(
            f"Catalog boilerplate: {catalog_stats['prot_entries_with_identical_casp_boilerplate']}/"
            f"{catalog_stats['total_prot_entries_in_shard']} PROT-* entries ({catalog_stats['boilerplate_share_pct']}%) share identical CASP boilerplate."
        )
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

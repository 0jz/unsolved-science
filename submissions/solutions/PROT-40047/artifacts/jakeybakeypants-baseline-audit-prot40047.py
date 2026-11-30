#!/usr/bin/env python3
"""
Reproducible zero-dependency live API baseline & anti-loophole spec audit for PROT-40047:
"De novo protein design enables the precise induction of RSV-neutralizing antibodies"
Source paper: Sesterhenn et al. (2020), Science, doi:10.1126/science.aay5051.

Audits:
  1. Crossref REST API: live citation verification of Sesterhenn et al. (2020, Science),
     Correia et al. (2014, Nature, RSV site II epitope scaffold), and McLellan et al.
     (2013, Science, prefusion-stabilized RSV F DS-Cav1 comparator).
  2. RCSB PDB v2 Search API: quantifies experimental RSV F structures, neutralizing-antibody
     co-complexes, de novo epitope-scaffold immunogens, and post-2024 holdout releases —
     exposing why monomer CASP RMSD/lDDT metrics miss epitope presentation, germline BCR
     engagement, and immunodominance.
  3. ClinicalTrials.gov v2 API: contrasts total & Phase 3 RSV vaccine clinical trials against
     trials using de novo / epitope-scaffold immunogens, quantifying the preclinical-to-human
     translation gap.

Run:
  python3 submissions/solutions/PROT-40047/artifacts/jakeybakeypants-baseline-audit-prot40047.py

Writes jakeybakeypants-baseline-audit-prot40047-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API fetches succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-prot40047-spec-audit/1.0"
RCSB_SEARCH_URL = "https://search.rcsb.org/rcsbsearch/v2/query"
CTGOV_URL = "https://clinicaltrials.gov/api/v2/studies"

CROSSREF_DOIS = [
    ("Sesterhenn et al. (2020, Science — source)", "10.1126/science.aay5051"),
    ("Correia et al. (2014, Nature — RSV site II)", "10.1038/nature12966"),
    ("McLellan et al. (2013, Science — DS-Cav1 preF)", "10.1126/science.1243283"),
]


def fetch_json(url: str, data: bytes | None = None, headers: dict[str, str] | None = None) -> Any:
    hdrs = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, data=data, headers=hdrs, method="POST" if data else "GET")
    with urllib.request.urlopen(req, timeout=25) as resp:
        raw = resp.read()
        if not raw:
            return {"total_count": 0}
        return json.loads(raw.decode("utf-8"))


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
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


def full_text_node(val: str) -> dict[str, Any]:
    return {"type": "terminal", "service": "full_text", "parameters": {"value": val}}


def ctgov_count(params: dict[str, str]) -> int:
    q = dict(params)
    q["countTotal"] = "true"
    q["pageSize"] = "1"
    url = f"{CTGOV_URL}?{urllib.parse.urlencode(q)}"
    res = fetch_json(url)
    return int(res.get("totalCount", 0))


def main() -> int:
    print("=" * 84)
    print("PROT-40047 SPEC AUDIT · DE NOVO RSV IMMUNOGEN DESIGN (CROSSREF + PDB + CT.GOV)")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:46s} | {m['year']} | cites={m['is_referenced_by_count']:5d} | {m['title'][:42]}")

    pdb_queries: list[tuple[str, dict[str, Any]]] = [
        ("rsv_fusion_all_pdb", full_text_node('"respiratory syncytial virus" AND "fusion"')),
        ("rsv_antibody_fab_complexes", full_text_node('"respiratory syncytial virus" AND ("antibody" OR "Fab" OR "neutralizing")')),
        ("epitope_scaffold_all_pdb", full_text_node('"epitope" AND "scaffold"')),
        (
            "rsv_fusion_post_2024",
            {
                "type": "group",
                "logical_operator": "and",
                "nodes": [
                    full_text_node('"respiratory syncytial virus" AND "fusion"'),
                    {
                        "type": "terminal",
                        "service": "text",
                        "parameters": {
                            "attribute": "rcsb_accession_info.initial_release_date",
                            "operator": "greater_or_equal",
                            "value": "2024-01-01T00:00:00Z",
                        },
                    },
                ],
            },
        ),
    ]
    pdb_counts: dict[str, int] = {}
    print("-" * 84)
    for name, q in pdb_queries:
        c = rcsb_count(q)
        pdb_counts[name] = c
        print(f"  RCSB PDB | {name:36s} = {c:6d}")

    ct_queries: list[tuple[str, dict[str, str]]] = [
        ("rsv_vaccine_all_trials", {"query.cond": "Respiratory Syncytial Virus", "query.intr": "vaccine"}),
        ("rsv_vaccine_phase3_trials", {"query.cond": "Respiratory Syncytial Virus", "query.intr": "vaccine", "filter.advanced": "AREA[Phase]PHASE3"}),
        ("rsv_prefusion_f_trials", {"query.cond": "Respiratory Syncytial Virus", "query.intr": "prefusion"}),
        ("rsv_denovo_epitope_scaffold_trials", {"query.cond": "Respiratory Syncytial Virus", "query.term": '"de novo" OR "epitope scaffold" OR "epitope-focused"'}),
    ]
    ct_counts: dict[str, int] = {}
    print("-" * 84)
    for name, params in ct_queries:
        c = ctgov_count(params)
        ct_counts[name] = c
        print(f"  CT.gov   | {name:36s} = {c:6d}")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "PROT-40047",
        "crossref_literature": lit,
        "rcsb_pdb_counts": pdb_counts,
        "clinicaltrials_gov_counts": ct_counts,
    }
    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40047-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    ok = (
        len(lit) == len(CROSSREF_DOIS)
        and pdb_counts["rsv_fusion_all_pdb"] > 50
        and ct_counts["rsv_vaccine_all_trials"] > 100
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

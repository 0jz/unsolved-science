#!/usr/bin/env python3
"""Live specification audit for LIFE-20075 (Proteins 2014 Dockground Model Benchmark).

Queries Crossref, OpenAlex, NCBI PMC JATS XML (PMC4962618), and RCSB PDB Search
API v2 live using Python 3.12 stdlib only, checks whether
verifiers/pending/life-20075 exists in the repository, and writes deterministic
results to jakeybakeypants-audit-life-20075-results.json.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.1002/prot.24385"
PMID = "23934791"
PMCID = "PMC4962618"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20075)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20075-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 20, data: bytes | None = None, headers: dict | None = None) -> dict:
    hdrs = dict(UA)
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, data=data, headers=hdrs)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_bytes(url: str, timeout: int = 20) -> bytes:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def main() -> int:
    # 1. Crossref metadata check
    cr_msg = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    crossref_audit = {
        "doi": cr_msg.get("DOI"),
        "title": (cr_msg.get("title") or [""])[0],
        "container_title": (cr_msg.get("container-title") or [""])[0],
        "type": cr_msg.get("type"),
        "published_date_parts": (cr_msg.get("published") or {}).get("date-parts"),
        "reference_count": cr_msg.get("reference-count"),
        "is_referenced_by_count": cr_msg.get("is-referenced-by-count"),
        "has_abstract": bool(cr_msg.get("abstract")),
        "authors": [
            " ".join(filter(None, [a.get("given"), a.get("family")]))
            for a in (cr_msg.get("author") or [])
        ],
    }

    # 2. OpenAlex check
    oa_raw = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    inv = oa_raw.get("abstract_inverted_index") or {}
    words = {pos: word for word, poss in inv.items() for pos in poss}
    oa_abs = " ".join(words[i] for i in sorted(words))
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "has_abstract_inverted_index": bool(inv),
        "primary_topic": (oa_raw.get("primary_topic") or {}).get("display_name"),
        "abstract_describes_dockground_suite": "dockground" in oa_abs.lower(),
    }

    # 3. NCBI PMC JATS XML full-text check (benchmark size & NEB distortion protocol)
    pmc_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id={PMCID}&retmode=xml"
    )
    root = ET.fromstring(pmc_xml)
    sections = [
        "".join(s.find("title").itertext()).strip()
        for s in root.findall(".//body/sec")
        if s.find("title") is not None
    ]
    paragraphs = [" ".join("".join(p.itertext()).split()) for p in root.findall(".//body//p")]
    full_text = " ".join(paragraphs)
    m_complexes = re.search(r"opposed to (\d+) in the current set", full_text)
    pmc_audit = {
        "pmid": PMID,
        "pmcid": PMCID,
        "section_titles": sections,
        "body_paragraph_count": len(paragraphs),
        "body_word_count": len(full_text.split()),
        "benchmark_complex_count_reported": int(m_complexes.group(1)) if m_complexes else None,
        "uses_nudged_elastic_band_to_native": "nudged elastic band" in full_text.lower(),
    }

    # 4. RCSB PDB Search v2 live structure counts (total vs. multi-protein-entity complexes)
    q_all = json.dumps(
        {
            "query": {
                "type": "terminal",
                "service": "text",
                "parameters": {
                    "attribute": "rcsb_entry_info.polymer_entity_count",
                    "operator": "greater_or_equal",
                    "value": 1,
                },
            },
            "return_type": "entry",
            "request_options": {"return_counts": True},
        }
    ).encode("utf-8")
    q_multi = json.dumps(
        {
            "query": {
                "type": "terminal",
                "service": "text",
                "parameters": {
                    "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                    "operator": "greater_or_equal",
                    "value": 2,
                },
            },
            "return_type": "entry",
            "request_options": {"return_counts": True},
        }
    ).encode("utf-8")
    all_pdb = fetch_json(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        data=q_all,
        headers={"Content-Type": "application/json"},
    ).get("total_count")
    multi_pdb = fetch_json(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        data=q_multi,
        headers={"Content-Type": "application/json"},
    ).get("total_count")
    rcsb_audit = {
        "total_pdb_entries": all_pdb,
        "multi_protein_entity_pdb_entries": multi_pdb,
        "multi_protein_fraction": round(multi_pdb / all_pdb, 4) if all_pdb else 0.0,
        "dockground_63_vs_multi_pdb_ratio": round(63 / multi_pdb, 6) if multi_pdb else 0.0,
    }

    # 5. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20075"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20075",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_63_complex_2013_dataset_resource_not_open_frontier": (
            pmc_audit["benchmark_complex_count_reported"] == 63
            and openalex_audit["abstract_describes_dockground_suite"]
        ),
        "uses_neb_interpolation_toward_native_bound_structure": pmc_audit["uses_nudged_elastic_band_to_native"],
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "rcsb_pdb_resolved": (all_pdb or 0) > 200000 and (multi_pdb or 0) > 50000,
    }

    report = {
        "problem_id": "LIFE-20075",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "ncbi_pmc": pmc_audit,
        "rcsb_pdb": rcsb_audit,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = all(loophole_checks.values())
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Live specification audit for LIFE-20064 (Physical Biology 2011 Perspective).

Queries Crossref, OpenAlex, NCBI PubMed & PMC JATS XML, and UniProtKB live
using Python 3.12 stdlib only, checks whether verifiers/pending/life-20064 exists
in the repository, and writes deterministic results to
jakeybakeypants-audit-life-20064-results.json.
"""
from __future__ import annotations

import json
import pathlib
import sys
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.1088/1478-3975/8/4/045002"
PMID = "21750364"
PMCID = "PMC3200556"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20064)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20064-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers=UA)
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

    # 2. OpenAlex taxonomy check
    oa_raw = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    pt = oa_raw.get("primary_topic") or {}
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "has_abstract_inverted_index": bool(oa_raw.get("abstract_inverted_index")),
        "primary_topic": {
            "id": pt.get("id"),
            "display_name": pt.get("display_name"),
            "score": pt.get("score"),
            "subfield": (pt.get("subfield") or {}).get("display_name"),
            "field": (pt.get("field") or {}).get("display_name"),
        },
    }

    # 3. NCBI PubMed MeSH + PMC JATS XML full-text structure check
    pm_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pubmed&id={PMID}&retmode=xml"
    )
    pm_root = ET.fromstring(pm_xml)
    mesh_terms = [mh.text for mh in pm_root.findall(".//MeshHeading/DescriptorName") if mh.text]

    pmc_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id={PMCID}&retmode=xml"
    )
    pmc_root = ET.fromstring(pmc_xml)
    art = pmc_root.find(".//article")
    sections = [
        "".join(s.find("title").itertext()).strip()
        for s in pmc_root.findall(".//body/sec")
        if s.find("title") is not None
    ]
    paragraphs = [" ".join("".join(p.itertext()).split()) for p in pmc_root.findall(".//body//p")]
    ncbi_audit = {
        "pmid": PMID,
        "pmcid": PMCID,
        "mesh_terms": mesh_terms,
        "jats_article_type": art.attrib.get("article-type") if art is not None else None,
        "section_titles": sections,
        "has_methods_or_results_section": any(
            k in " ".join(sections).lower() for k in ("method", "result", "material", "experiment")
        ),
        "body_paragraph_count": len(paragraphs),
        "body_word_count": sum(len(p.split()) for p in paragraphs),
    }

    # 4. UniProtKB live check on canonical Xenopus & human morphogenesis mechanobiology proteins
    mech_specs = [
        ("P30944", "Xenopus laevis Cadherin-1 (cdh1) — cell-cell mechanical adhesion"),
        ("P26233", "Xenopus laevis Catenin beta-1 (ctnnb1) — mechanosensitive adherens junction"),
        ("Q91740", "Xenopus laevis Fibronectin (fn1) — ECM stiffness & convergent extension"),
        ("P46937", "Homo sapiens YAP1 — Hippo mechanical-stress transcriptional effector"),
        ("Q92508", "Homo sapiens PIEZO1 — mechanosensitive ion channel"),
    ]
    uniprot_targets = []
    for acc, role in mech_specs:
        u = fetch_json(f"https://rest.uniprot.org/uniprotkb/{acc}.json")
        pname = (
            u.get("proteinDescription", {})
            .get("recommendedName", {})
            .get("fullName", {})
            .get("value", "")
        )
        uniprot_targets.append(
            {
                "accession": acc,
                "entry_type": u.get("entryType"),
                "protein_name": pname,
                "organism": (u.get("organism") or {}).get("scientificName"),
                "sequence_length": (u.get("sequence") or {}).get("length"),
                "benchmark_role": role,
            }
        )

    # 5. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20064"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20064",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_perspective_synthesis_no_methods_results": (
            not ncbi_audit["has_methods_or_results_section"]
            and "Perspective" in ncbi_audit["section_titles"]
            and crossref_audit["reference_count"] >= 150
        ),
        "taxonomy_mismatch_cell_dev_bio_filed_under_imaging": (
            openalex_audit["primary_topic"]["subfield"] == "Cell Biology"
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "uniprot_mechanobiology_targets_resolved": len(uniprot_targets),
    }

    report = {
        "problem_id": "LIFE-20064",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "ncbi": ncbi_audit,
        "uniprot_mechanobiology_targets": uniprot_targets,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_perspective_synthesis_no_methods_results"]
        and loophole_checks["taxonomy_mismatch_cell_dev_bio_filed_under_imaging"]
        and loophole_checks["no_implemented_verifier"]
        and loophole_checks["uniprot_mechanobiology_targets_resolved"] == 5
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

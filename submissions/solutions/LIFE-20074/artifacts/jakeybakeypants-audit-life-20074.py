#!/usr/bin/env python3
"""Live specification audit for LIFE-20074 (Frontiers in Genome Editing 2020 Editorial).

Queries Crossref, OpenAlex, NCBI PubMed & PMC JATS XML, and UniProtKB live
using Python 3.12 stdlib only, checks whether verifiers/pending/life-20074 exists
in the repository, and writes deterministic results to
jakeybakeypants-audit-life-20074-results.json.
"""
from __future__ import annotations

import json
import pathlib
import sys
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.3389/fgeed.2020.00002"
PMID = "34713211"
PMCID = "PMC8525352"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20074)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20074-results.json")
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
        "first_author": " ".join(
            filter(
                None,
                [
                    (cr_msg.get("author") or [{}])[0].get("given"),
                    (cr_msg.get("author") or [{}])[0].get("family"),
                ],
            )
        ),
    }

    # 2. OpenAlex check
    oa_raw = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "has_abstract_inverted_index": bool(oa_raw.get("abstract_inverted_index")),
        "primary_topic": (oa_raw.get("primary_topic") or {}).get("display_name"),
    }

    # 3. NCBI PubMed + PMC JATS XML check
    pm_raw = fetch_json(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esummary.fcgi?db=pubmed&id={PMID}&retmode=json"
    )
    pm_rec = pm_raw.get("result", {}).get(PMID, {})
    pmc_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id={PMCID}&retmode=xml"
    )
    root = ET.fromstring(pmc_xml)
    art = root.find(".//article")
    sections = [
        "".join(s.find("title").itertext()).strip()
        for s in root.findall(".//body/sec")
        if s.find("title") is not None
    ]
    paragraphs = [" ".join("".join(p.itertext()).split()) for p in root.findall(".//body//p")]
    ncbi_audit = {
        "pmid": PMID,
        "pmcid": PMCID,
        "pubmed_pubtypes": pm_rec.get("pubtype", []),
        "jats_article_type": art.attrib.get("article-type") if art is not None else None,
        "section_titles": sections,
        "body_paragraph_count": len(paragraphs),
        "body_word_count": sum(len(p.split()) for p in paragraphs),
    }

    # 4. UniProtKB live check on canonical plant genome-editing targets/tools
    uniprot_specs = [
        ("Q2R3P9", "Oryza sativa SWEET14 — canonical CRISPR promoter-edited disease-resistance target"),
        ("Q99ZW2", "Streptococcus pyogenes Cas9 — canonical RNA-guided endonuclease"),
        ("Q07356", "Arabidopsis thaliana PDS3 — canonical visual albino editing reporter"),
    ]
    uniprot_targets = []
    for acc, role in uniprot_specs:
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
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20074"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20074",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_short_editorial": (
            "Editorial" in (ncbi_audit["pubmed_pubtypes"] or [])
            and ncbi_audit["jats_article_type"] == "editorial"
        ),
        "source_lacks_abstract": (
            not crossref_audit["has_abstract"] and not openalex_audit["has_abstract_inverted_index"]
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "uniprot_targets_resolved": len(uniprot_targets),
    }

    report = {
        "problem_id": "LIFE-20074",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "ncbi": ncbi_audit,
        "uniprot_targets": uniprot_targets,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_short_editorial"]
        and loophole_checks["source_lacks_abstract"]
        and loophole_checks["no_implemented_verifier"]
        and loophole_checks["uniprot_targets_resolved"] == 3
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

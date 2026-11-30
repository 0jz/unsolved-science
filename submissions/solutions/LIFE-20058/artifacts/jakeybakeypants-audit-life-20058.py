#!/usr/bin/env python3
"""Live specification audit for LIFE-20058 (Frontiers in Genetics 2014).

Queries Crossref, OpenAlex, NCBI PMC JATS XML, and UniProtKB live using
Python 3.12 stdlib only, checks whether verifiers/pending/life-20058 exists
in the repository, and writes deterministic results to
jakeybakeypants-audit-life-20058-results.json.
"""
from __future__ import annotations

import json
import pathlib
import sys
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.3389/fgene.2014.00197"
PMID = "25071827"
PMCID = "PMC4085548"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20058)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20058-results.json")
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

    # 2. OpenAlex check (including reconstructed stub abstract)
    oa_raw = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    inv = oa_raw.get("abstract_inverted_index") or {}
    words = {pos: word for word, poss in inv.items() for pos in poss}
    oa_abstract = " ".join(words[i] for i in sorted(words))
    pt = oa_raw.get("primary_topic") or {}
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "abstract_reconstructed": oa_abstract,
        "abstract_is_doi_title_stub": oa_abstract.lower().startswith("doi:"),
        "primary_topic": {
            "id": pt.get("id"),
            "display_name": pt.get("display_name"),
            "subfield": (pt.get("subfield") or {}).get("display_name"),
            "field": (pt.get("field") or {}).get("display_name"),
        },
    }

    # 3. NCBI PMC JATS XML check
    pmc_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id={PMCID}&retmode=xml"
    )
    root = ET.fromstring(pmc_xml)
    art = root.find(".//article")
    jats_type = art.attrib.get("article-type") if art is not None else None
    sections = [
        "".join(s.find("title").itertext()).strip()
        for s in root.findall(".//body/sec")
        if s.find("title") is not None
    ]
    paragraphs = [" ".join("".join(p.itertext()).split()) for p in root.findall(".//body//p")]
    pmc_audit = {
        "pmid": PMID,
        "pmcid": PMCID,
        "jats_article_type": jats_type,
        "section_titles": sections,
        "body_paragraph_count": len(paragraphs),
        "body_word_count": sum(len(p.split()) for p in paragraphs),
    }

    # 4. UniProtKB live check on canonical epigenetic DNA methylation maintenance machinery
    epigenetic_specs = [
        ("P34881", "Arabidopsis CG maintenance methyltransferase (MET1 / DMT1)"),
        ("Q94F88", "Arabidopsis CHG chromomethylase (CMT3)"),
        ("P26358", "Human maintenance DNA methyltransferase (DNMT1)"),
        ("Q9Y6K1", "Human de novo DNA methyltransferase (DNMT3A)"),
    ]
    uniprot_targets = []
    for acc, role in epigenetic_specs:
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
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20058"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20058",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_editorial_not_experiment": pmc_audit["jats_article_type"] == "editorial",
        "openalex_abstract_is_doi_title_stub": openalex_audit["abstract_is_doi_title_stub"],
        "crossref_lacks_abstract": not crossref_audit["has_abstract"],
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "uniprot_epigenetic_targets_resolved": len(uniprot_targets),
    }

    report = {
        "problem_id": "LIFE-20058",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "ncbi_pmc": pmc_audit,
        "uniprot_epigenetic_targets": uniprot_targets,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_editorial_not_experiment"]
        and loophole_checks["openalex_abstract_is_doi_title_stub"]
        and loophole_checks["crossref_lacks_abstract"]
        and loophole_checks["no_implemented_verifier"]
        and loophole_checks["uniprot_epigenetic_targets_resolved"] == 4
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

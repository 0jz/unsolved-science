#!/usr/bin/env python3
"""Live specification audit for LIFE-20050 (Frontiers in Microbiology 2017 Editorial).

Queries Crossref, NCBI PubMed esummary, NCBI PMC JATS XML, OpenAlex, and UniProtKB live
using Python 3.12 stdlib only, checks whether verifiers/pending/life-20050 exists,
and writes deterministic results to jakeybakeypants-audit-life-20050-results.json.
"""
from __future__ import annotations

import json
import pathlib
import sys
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.3389/fmicb.2017.00860"
PMID = "28596756"
PMCID = "PMC5442230"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20050)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20050-results.json")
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
    cr_raw = fetch_json(f"https://api.crossref.org/works/{DOI}")
    cr_msg = cr_raw["message"]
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

    # 2. NCBI PubMed esummary publication-type check
    pubmed_url = (
        "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esummary.fcgi?"
        + urllib.parse.urlencode({"db": "pubmed", "id": PMID, "retmode": "json"})
    )
    pm_raw = fetch_json(pubmed_url)
    pm_rec = pm_raw.get("result", {}).get(PMID, {})
    pub_types = pm_rec.get("pubtype", [])
    article_ids = {aid.get("idtype"): aid.get("value") for aid in pm_rec.get("articleids", [])}
    pubmed_audit = {
        "pmid": PMID,
        "pmcid": article_ids.get("pmc", PMCID),
        "doi": article_ids.get("doi"),
        "pub_types": pub_types,
        "is_editorial": "Editorial" in pub_types,
    }

    # 3. NCBI PMC JATS XML full-text structure check
    pmc_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id={PMCID}&retmode=xml"
    )
    root = ET.fromstring(pmc_xml)
    art = root.find(".//article")
    article_type = art.attrib.get("article-type") if art is not None else None
    paragraphs = [
        " ".join("".join(p.itertext()).split()) for p in root.findall(".//body/p")
    ]
    full_text = " ".join(paragraphs)
    pmc_audit = {
        "pmcid": PMCID,
        "jats_article_type": article_type,
        "body_paragraph_count": len(paragraphs),
        "body_word_count": len(full_text.split()),
        "mentions_virology_specialty_invitation": "invitation for plant virologists" in full_text.lower(),
        "mentions_model_vs_field_gap": "complex ecosystems" in full_text.lower(),
        "mentions_eif4e": "eif4e" in full_text.lower(),
        "mentions_p19_artifact": "kontra et al." in full_text.lower(),
    }

    # 4. OpenAlex metadata check
    oa_raw = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "has_abstract_inverted_index": bool(oa_raw.get("abstract_inverted_index")),
        "primary_topic": (oa_raw.get("primary_topic") or {}).get("display_name"),
    }

    # 5. UniProtKB live check on key host-antiviral & viral suppressor proteins discussed in the text
    uniprot_accessions = [
        ("O04379", "Host antiviral RNAi effector (Arabidopsis AGO1)"),
        ("P84634", "Host antiviral Dicer (Arabidopsis DCL4)"),
        ("Q9SG02", "Host viral siRNA amplifier (Arabidopsis RDR6)"),
        ("O23252", "Host recessive potyvirus resistance factor (Arabidopsis eIF4E1 / CUM1)"),
        ("P50625", "Viral RNA silencing suppressor (TBSV p19)"),
    ]
    uniprot_targets = []
    for acc, role in uniprot_accessions:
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
                "role_in_paper": role,
            }
        )

    # 6. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20050"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20050",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    # Deterministic loophole flags
    loophole_checks = {
        "source_is_editorial_not_primary_research": (
            pubmed_audit["is_editorial"] and pmc_audit["jats_article_type"] == "editorial"
        ),
        "source_lacks_abstract": (
            not crossref_audit["has_abstract"]
            and not openalex_audit["has_abstract_inverted_index"]
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "curated_uniprot_targets_resolved": len(uniprot_targets),
    }

    report = {
        "problem_id": "LIFE-20050",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "ncbi_pubmed": pubmed_audit,
        "ncbi_pmc": pmc_audit,
        "openalex": openalex_audit,
        "uniprot_targets": uniprot_targets,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_editorial_not_primary_research"]
        and loophole_checks["source_lacks_abstract"]
        and loophole_checks["no_implemented_verifier"]
        and loophole_checks["curated_uniprot_targets_resolved"] >= 5
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

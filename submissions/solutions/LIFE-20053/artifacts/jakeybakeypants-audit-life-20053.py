#!/usr/bin/env python3
"""Live specification audit for LIFE-20053 (Functional & Integrative Genomics 2023).

Queries Crossref, OpenAlex, NCBI PubMed XML, and UniProtKB live using Python 3.12
stdlib only, checks whether verifiers/pending/life-20053 exists in the repository,
and writes deterministic results to jakeybakeypants-audit-life-20053-results.json.
"""
from __future__ import annotations

import json
import pathlib
import sys
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.1007/s10142-023-01036-w"
PMID = "37022538"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20053)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20053-results.json")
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
        "author_count": len(cr_msg.get("author") or []),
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
    primary_topic = oa_raw.get("primary_topic") or {}
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "has_abstract_inverted_index": bool(oa_raw.get("abstract_inverted_index")),
        "primary_topic": primary_topic.get("display_name"),
    }

    # 3. NCBI PubMed XML check (PublicationType, MeSH descriptors, Abstract)
    pm_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pubmed&id={PMID}&retmode=xml"
    )
    root = ET.fromstring(pm_xml)
    pub_types = [pt.text for pt in root.findall(".//PublicationType") if pt.text]
    mesh_terms = [mh.text for mh in root.findall(".//MeshHeading/DescriptorName") if mh.text]
    abstract_text = " ".join(
        " ".join("".join(a.itertext()).split()) for a in root.findall(".//AbstractText")
    )
    pubmed_audit = {
        "pmid": PMID,
        "publication_types": pub_types,
        "is_review": "Review" in pub_types,
        "mesh_terms": mesh_terms,
        "has_plant_mesh_scope": any(
            m in mesh_terms for m in ("Plants, Genetically Modified", "Genome, Plant", "Plant Breeding", "Crops, Agricultural")
        ),
        "has_human_medical_mesh": any("Human" in m or "Medicine" in m for m in mesh_terms),
        "abstract_word_count": len(abstract_text.split()),
        "abstract_states_current_review": "the current review" in abstract_text.lower(),
    }

    # 4. UniProtKB live check on canonical CRISPR nucleases & plant reporter gene
    uniprot_specs = [
        ("Q99ZW2", "SpCas9 (Streptococcus pyogenes CRISPR-Cas9 endonuclease)"),
        ("U2UMQ6", "AsCas12a (Acidaminococcus sp. CRISPR-Cas12a endonuclease)"),
        ("A0Q7Q2", "FnCas12a (Francisella novicida CRISPR-Cas12a endonuclease)"),
        ("Q07356", "AtPDS3 (Arabidopsis phytoene desaturase visual knockout marker)"),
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
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20053"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20053",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_review_article": (
            openalex_audit["type"] == "review"
            and pubmed_audit["is_review"]
            and pubmed_audit["abstract_states_current_review"]
        ),
        "taxonomy_mismatch_genomic_medicine_vs_plant_mesh": (
            pubmed_audit["has_plant_mesh_scope"] and not pubmed_audit["has_human_medical_mesh"]
        ),
        "crossref_and_openalex_lack_abstract": (
            not crossref_audit["has_abstract"] and not openalex_audit["has_abstract_inverted_index"]
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "uniprot_targets_resolved": len(uniprot_targets),
    }

    report = {
        "problem_id": "LIFE-20053",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "pubmed": pubmed_audit,
        "uniprot_targets": uniprot_targets,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_review_article"]
        and loophole_checks["taxonomy_mismatch_genomic_medicine_vs_plant_mesh"]
        and loophole_checks["no_implemented_verifier"]
        and loophole_checks["uniprot_targets_resolved"] == 4
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Live specification audit for LIFE-20055 (Current Opinion in Biotechnology 2020).

Queries Crossref, OpenAlex, NCBI PubMed XML, and UniProtKB (including total vs.
reviewed Swiss-Prot counts for Yarrowia lipolytica taxid 4952 and core MVA/ACL
enzymes) live using Python 3.12 stdlib only, checks whether
verifiers/pending/life-20055 exists, and writes deterministic results to
jakeybakeypants-audit-life-20055-results.json.
"""
from __future__ import annotations

import json
import pathlib
import sys
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.1016/j.copbio.2020.02.020"
PMID = "32299032"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20055)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20055-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 20) -> tuple[dict, dict]:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        hdrs = {k.lower(): v for k, v in resp.headers.items()}
        return json.loads(resp.read().decode("utf-8")), hdrs


def fetch_bytes(url: str, timeout: int = 20) -> bytes:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def main() -> int:
    # 1. Crossref metadata check
    cr_raw, _ = fetch_json(f"https://api.crossref.org/works/{DOI}")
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

    # 2. OpenAlex check
    oa_raw, _ = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "has_abstract_inverted_index": bool(oa_raw.get("abstract_inverted_index")),
        "primary_topic": (oa_raw.get("primary_topic") or {}).get("display_name"),
    }

    # 3. NCBI PubMed XML check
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
        "abstract_word_count": len(abstract_text.split()),
        "mentions_three_main_challenges": "three main challenges" in abstract_text.lower(),
    }

    # 4. UniProtKB live annotation gap check for Yarrowia lipolytica (taxid 4952)
    _, hdr_all = fetch_json(
        "https://rest.uniprot.org/uniprotkb/search?"
        + urllib.parse.urlencode({"query": "taxonomy_id:4952", "format": "json", "size": "1"})
    )
    _, hdr_rev = fetch_json(
        "https://rest.uniprot.org/uniprotkb/search?"
        + urllib.parse.urlencode({"query": "taxonomy_id:4952 AND reviewed:true", "format": "json", "size": "1"})
    )
    total_yl = int(hdr_all.get("x-total-results", 0))
    reviewed_yl = int(hdr_rev.get("x-total-results", 0))

    mva_accessions = [
        ("Q6C704", "HMG1 (HMG-CoA reductase)"),
        ("Q6BZW0", "ERG13 (HMG-CoA synthase)"),
        ("Q6C6W3", "ERG20 (Farnesyl pyrophosphate synthase)"),
        ("Q6C7Y1", "ACL2 (ATP citrate synthase subunit)"),
        ("Q6C3H5", "ACL1 (ATP citrate synthase subunit)"),
    ]
    mva_enzymes = []
    for acc, role in mva_accessions:
        u, _ = fetch_json(f"https://rest.uniprot.org/uniprotkb/{acc}.json")
        pn = (
            u.get("proteinDescription", {}).get("recommendedName")
            or (u.get("proteinDescription", {}).get("submittedName") or [{}])[0]
        ).get("fullName", {}).get("value", "")
        mva_enzymes.append(
            {
                "accession": acc,
                "entry_type": u.get("entryType"),
                "protein_name": pn,
                "organism": (u.get("organism") or {}).get("scientificName"),
                "sequence_length": (u.get("sequence") or {}).get("length"),
                "pathway_role": role,
            }
        )

    uniprot_audit = {
        "yarrowia_taxid": 4952,
        "total_uniprot_entries": total_yl,
        "reviewed_swissprot_entries": reviewed_yl,
        "reviewed_fraction": round(reviewed_yl / total_yl, 6) if total_yl else 0.0,
        "core_mva_acl_enzymes": mva_enzymes,
        "all_core_mva_enzymes_unreviewed": all(
            "unreviewed" in e["entry_type"].lower() for e in mva_enzymes
        ),
    }

    # 5. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20055"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20055",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_review_article": (
            openalex_audit["type"] == "review" and pubmed_audit["is_review"]
        ),
        "crossref_and_openalex_lack_abstract": (
            not crossref_audit["has_abstract"] and not openalex_audit["has_abstract_inverted_index"]
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "yarrowia_core_mva_unreviewed_in_swissprot": uniprot_audit["all_core_mva_enzymes_unreviewed"],
    }

    report = {
        "problem_id": "LIFE-20055",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "pubmed": pubmed_audit,
        "uniprot_yarrowia": uniprot_audit,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_review_article"]
        and loophole_checks["crossref_and_openalex_lack_abstract"]
        and loophole_checks["no_implemented_verifier"]
        and loophole_checks["yarrowia_core_mva_unreviewed_in_swissprot"]
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

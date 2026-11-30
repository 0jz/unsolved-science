#!/usr/bin/env python3
"""Live specification audit for LIFE-20061 (Nature Biotechnology 2023 Career Feature).

Queries Crossref, OpenAlex, NCBI PubMed XML, and Nature article metadata live
using Python 3.12 stdlib only, checks whether verifiers/pending/life-20061
exists in the repository, and writes deterministic results to
jakeybakeypants-audit-life-20061-results.json.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.1038/s41587-023-01891-9"
PMID = "37568018"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20061)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20061-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_bytes(url: str, timeout: int = 20) -> bytes:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def fetch_text(url: str, timeout: int = 20) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8", errors="ignore")


def main() -> int:
    # 1. Crossref metadata check
    cr_msg = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    crossref_audit = {
        "doi": cr_msg.get("DOI"),
        "title": (cr_msg.get("title") or [""])[0],
        "container_title": (cr_msg.get("container-title") or [""])[0],
        "type": cr_msg.get("type"),
        "volume": cr_msg.get("volume"),
        "issue": cr_msg.get("issue"),
        "page": cr_msg.get("page"),
        "published_date_parts": (cr_msg.get("published") or {}).get("date-parts"),
        "reference_count": cr_msg.get("reference-count"),
        "is_referenced_by_count": cr_msg.get("is-referenced-by-count"),
        "has_abstract": bool(cr_msg.get("abstract")),
        "author_count": len(cr_msg.get("author") or []),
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

    # 3. NCBI PubMed XML check
    pm_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pubmed&id={PMID}&retmode=xml"
    )
    root = ET.fromstring(pm_xml)
    pub_types = [pt.text for pt in root.findall(".//PublicationType") if pt.text]
    mesh_terms = [mh.text for mh in root.findall(".//MeshHeading/DescriptorName") if mh.text]
    abs_text = " ".join(
        " ".join("".join(a.itertext()).split()) for a in root.findall(".//AbstractText")
    )
    pubmed_audit = {
        "pmid": PMID,
        "publication_types": pub_types,
        "mesh_terms": mesh_terms,
        "pages": root.findtext(".//MedlinePgn"),
        "has_abstract": bool(abs_text.strip()),
    }

    # 4. Nature Biotechnology HTML article-type check
    html = fetch_text("https://www.nature.com/articles/s41587-023-01891-9")
    m_cat = re.search(r'<meta[^>]+name="citation_article_type"[^>]+content="([^"]+)"', html)
    m_dc = re.search(r'<meta[^>]+name="dc\.type"[^>]+content="([^"]+)"', html)
    nature_audit = {
        "citation_article_type": m_cat.group(1) if m_cat else None,
        "dc_type": m_dc.group(1) if m_dc else None,
        "is_career_feature": (m_cat.group(1) == "Career Feature") if m_cat else False,
    }

    # 5. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20061"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20061",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_career_feature_not_experimental_study": nature_audit["is_career_feature"],
        "zero_abstract_across_all_three_registries": (
            not crossref_audit["has_abstract"]
            and not openalex_audit["has_abstract_inverted_index"]
            and not pubmed_audit["has_abstract"]
        ),
        "short_four_page_twelve_ref_commentary": (
            crossref_audit["page"] == "1171-1174" and crossref_audit["reference_count"] == 12
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
    }

    report = {
        "problem_id": "LIFE-20061",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "pubmed": pubmed_audit,
        "nature": nature_audit,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = all(loophole_checks.values())
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Live specification audit for LIFE-20054 (Frontiers in Neuroergonomics 2020).

Queries Crossref, OpenAlex, NCBI PubMed & PMC JATS XML, and ClinicalTrials.gov v2
live using Python 3.12 stdlib only, checks whether verifiers/pending/life-20054
exists in the repository, and writes deterministic results to
jakeybakeypants-audit-life-20054-results.json.
"""
from __future__ import annotations

import json
import pathlib
import sys
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.3389/fnrgo.2020.602504"
PMID = "38234311"
PMCID = "PMC10790858"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20054)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20054-results.json")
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

    # 3. NCBI PubMed + PMC JATS XML structure check
    pm_raw = fetch_json(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esummary.fcgi?db=pubmed&id={PMID}&retmode=json"
    )
    pm_rec = pm_raw.get("result", {}).get(PMID, {})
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
    full_text = " ".join(paragraphs).lower()
    ncbi_audit = {
        "pmid": PMID,
        "pmcid": PMCID,
        "pubmed_pubtypes": pm_rec.get("pubtype", []),
        "jats_article_type": jats_type,
        "section_titles": sections,
        "body_paragraph_count": len(paragraphs),
        "body_word_count": len(full_text.split()),
        "discusses_low_snr_and_artifacts": ("low signal-to-noise-ratio" in full_text or "snr" in full_text),
        "discusses_closed_loop_adaptive": "closed-loop" in full_text,
    }

    # 4. ClinicalTrials.gov v2 live translational landscape for EEG mental workload / BCI / neuroergonomics
    ct_url = (
        "https://clinicaltrials.gov/api/v2/studies?"
        + urllib.parse.urlencode(
            {
                "query.term": 'EEG ("mental workload" OR "brain-computer interface" OR neuroergonomics)',
                "countTotal": "true",
                "pageSize": "50",
            }
        )
    )
    ct_raw = fetch_json(ct_url)
    ct_studies = ct_raw.get("studies", [])
    phase_counts: dict[str, int] = {}
    interventional = 0
    completed = 0
    for s in ct_studies:
        ps = s.get("protocolSection", {})
        dm = ps.get("designModule", {})
        sm = ps.get("statusModule", {})
        if dm.get("studyType") == "INTERVENTIONAL":
            interventional += 1
        if sm.get("overallStatus") == "COMPLETED":
            completed += 1
        phases = dm.get("phases") or ["NA"]
        for ph in phases:
            phase_counts[ph] = phase_counts.get(ph, 0) + 1

    clinicaltrials_audit = {
        "total_matching_studies": ct_raw.get("totalCount"),
        "sampled_studies": len(ct_studies),
        "sampled_interventional": interventional,
        "sampled_completed": completed,
        "sampled_phase_distribution": phase_counts,
        "sampled_phase3_count": phase_counts.get("PHASE3", 0),
    }

    # 5. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20054"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20054",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_editorial_not_benchmark": (
            "Editorial" in (ncbi_audit["pubmed_pubtypes"] or [])
            and ncbi_audit["jats_article_type"] == "editorial"
        ),
        "source_lacks_abstract": (
            not crossref_audit["has_abstract"] and not openalex_audit["has_abstract_inverted_index"]
        ),
        "no_implemented_docker_verifier": not repo_checks["verifier_exists_in_repo"],
        "clinicaltrials_resolved": len(ct_studies) > 0,
    }

    report = {
        "problem_id": "LIFE-20054",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "ncbi": ncbi_audit,
        "clinicaltrials_landscape": clinicaltrials_audit,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_editorial_not_benchmark"]
        and loophole_checks["source_lacks_abstract"]
        and loophole_checks["no_implemented_docker_verifier"]
        and loophole_checks["clinicaltrials_resolved"]
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

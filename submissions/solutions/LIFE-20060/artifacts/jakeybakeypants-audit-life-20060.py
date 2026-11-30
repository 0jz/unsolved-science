#!/usr/bin/env python3
"""Live specification audit for LIFE-20060 (Frontiers in Animal Science 2021).

Queries Crossref, OpenAlex, Frontiers article metadata, and World Bank Open Data
(AG.PRD.LVSK.XD) live using Python 3.12 stdlib only, checks whether
verifiers/pending/life-20060 exists in the repository, and writes deterministic
results to jakeybakeypants-audit-life-20060-results.json.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys
import urllib.request
from datetime import datetime, timezone

DOI = "10.3389/fanim.2021.650324"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20060)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20060-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 25) -> dict | list:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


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

    # 2. OpenAlex taxonomy and abstract check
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
            "domain": (pt.get("domain") or {}).get("display_name"),
        },
    }

    # 3. Frontiers article-type and structure check
    html = fetch_text(f"https://www.frontiersin.org/articles/{DOI}/full")
    m_type = re.search(r'<meta[^>]+name="citation_article_type"[^>]+content="([^"]+)"', html)
    m_date = re.search(r'<meta[^>]+name="citation_publication_date"[^>]+content="([^"]+)"', html)
    raw_headings = re.findall(r"<h[123][^>]*>(.*?)</h[123]>", html, re.S)
    headings = [re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", h)).strip() for h in raw_headings]
    headings = [h for h in headings if h]
    frontiers_audit = {
        "citation_article_type": m_type.group(1) if m_type else None,
        "citation_publication_date": m_date.group(1) if m_date else None,
        "is_specialty_grand_challenge": (m_type.group(1) == "Specialty Grand Challenge") if m_type else False,
        "section_headings": headings[:12],
    }

    # 4. World Bank Open Data global livestock production index (2010-2023)
    wb_raw = fetch_json(
        "https://api.worldbank.org/v2/country/WLD/indicator/AG.PRD.LVSK.XD?format=json&date=2010:2023",
        timeout=30,
    )
    rows = wb_raw[1] if isinstance(wb_raw, list) and len(wb_raw) > 1 and isinstance(wb_raw[1], list) else []
    pts = sorted(
        [(r["date"], round(float(r["value"]), 3)) for r in rows if r.get("value") is not None],
        key=lambda x: x[0],
    )
    worldbank_livestock_baseline = {
        "indicator": "AG.PRD.LVSK.XD",
        "label": "Livestock production index (2014-2016 = 100)",
        "earliest": {"year": pts[0][0], "value": pts[0][1]} if pts else None,
        "latest": {"year": pts[-1][0], "value": pts[-1][1]} if pts else None,
        "observations": len(pts),
    }

    # 5. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20060"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20060",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_specialty_grand_challenge": frontiers_audit["is_specialty_grand_challenge"],
        "source_lacks_abstract": (
            not crossref_audit["has_abstract"] and not openalex_audit["has_abstract_inverted_index"]
        ),
        "taxonomy_mismatch_animal_science_filed_under_crop_agronomy": (
            crossref_audit["container_title"] == "Frontiers in Animal Science"
            and openalex_audit["primary_topic"]["subfield"] == "Plant Science"
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "worldbank_livestock_resolved": worldbank_livestock_baseline["latest"] is not None,
    }

    report = {
        "problem_id": "LIFE-20060",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "frontiers": frontiers_audit,
        "worldbank_livestock_baseline": worldbank_livestock_baseline,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_specialty_grand_challenge"]
        and loophole_checks["source_lacks_abstract"]
        and loophole_checks["taxonomy_mismatch_animal_science_filed_under_crop_agronomy"]
        and loophole_checks["no_implemented_verifier"]
        and loophole_checks["worldbank_livestock_resolved"]
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

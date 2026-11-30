#!/usr/bin/env python3
"""Live specification audit for LIFE-20051 (Frontiers in Environmental Science 2014).

Queries Crossref, OpenAlex, Frontiers article metadata, and World Bank Open Data
indicators (2014 vs. latest) live using Python 3.12 stdlib only, checks whether
verifiers/pending/life-20051 exists in the repository, and writes deterministic
results to jakeybakeypants-audit-life-20051-results.json.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys
import urllib.request
from datetime import datetime, timezone

DOI = "10.3389/fenvs.2014.00001"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20051)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20051-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 20) -> dict | list:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_text(url: str, timeout: int = 20) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8", errors="ignore")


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

    # 2. OpenAlex taxonomy and citation check
    oa_raw = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    primary_topic = oa_raw.get("primary_topic") or {}
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "has_abstract_inverted_index": bool(oa_raw.get("abstract_inverted_index")),
        "primary_topic": {
            "id": primary_topic.get("id"),
            "display_name": primary_topic.get("display_name"),
            "score": primary_topic.get("score"),
            "subfield": (primary_topic.get("subfield") or {}).get("display_name"),
            "field": (primary_topic.get("field") or {}).get("display_name"),
            "domain": (primary_topic.get("domain") or {}).get("display_name"),
        },
        "all_topics": [
            {
                "display_name": t.get("display_name"),
                "domain": (t.get("domain") or {}).get("display_name"),
                "score": round(float(t.get("score", 0.0)), 4),
            }
            for t in (oa_raw.get("topics") or [])
        ],
    }

    # 3. Frontiers article-type and section-heading check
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
        "section_headings": headings[:15],
    }

    # 4. World Bank Open Data live baseline (2014 vs latest available) for global land-use
    wb_indicators = {
        "AG.LND.AGRI.ZS": "Agricultural land (% of land area)",
        "AG.LND.FRST.ZS": "Forest area (% of land area)",
    }
    worldbank_baseline = {}
    for code, label in wb_indicators.items():
        wb_raw = fetch_json(
            f"https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2014:2023",
            timeout=30,
        )
        rows = wb_raw[1] if isinstance(wb_raw, list) and len(wb_raw) > 1 and isinstance(wb_raw[1], list) else []
        pts = [(r["date"], round(float(r["value"]), 3)) for r in rows if r.get("value") is not None]
        pts.sort(key=lambda x: x[0])
        worldbank_baseline[code] = {
            "label": label,
            "earliest": {"year": pts[0][0], "value": pts[0][1]} if pts else None,
            "latest": {"year": pts[-1][0], "value": pts[-1][1]} if pts else None,
            "observations": len(pts),
        }

    # 5. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20051"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20051",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    # Deterministic loophole flags
    loophole_checks = {
        "source_is_specialty_grand_challenge_editorial": frontiers_audit["is_specialty_grand_challenge"],
        "source_lacks_abstract": (
            not crossref_audit["has_abstract"] and not openalex_audit["has_abstract_inverted_index"]
        ),
        "crossref_missing_references": crossref_audit["reference_count"] == 0,
        "taxonomy_mismatch_social_sciences_vs_ecology": (
            openalex_audit["primary_topic"]["domain"] == "Social Sciences"
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "worldbank_indicators_resolved": sum(
            1 for v in worldbank_baseline.values() if v["latest"] is not None
        ),
    }

    report = {
        "problem_id": "LIFE-20051",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "frontiers": frontiers_audit,
        "worldbank_global_baseline": worldbank_baseline,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_specialty_grand_challenge_editorial"]
        and loophole_checks["source_lacks_abstract"]
        and loophole_checks["no_implemented_verifier"]
        and loophole_checks["worldbank_indicators_resolved"] == 2
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

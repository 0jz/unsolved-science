#!/usr/bin/env python3
"""Live specification audit for LIFE-20068 (Crop Science 2012 CSSA Policy Manifesto).

Queries Crossref, OpenAlex, and World Bank Open Data (AG.YLD.CREL.KG) live using
Python 3.12 stdlib only, verifies the six-pillar society policy agenda structure,
checks whether verifiers/pending/life-20068 exists in the repository, and writes
deterministic results to jakeybakeypants-audit-life-20068-results.json.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys
import urllib.request
from datetime import datetime, timezone

DOI = "10.2135/cropsci2011.12.0668"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20068)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20068-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 30) -> dict | list:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def main() -> int:
    # 1. Crossref metadata + abstract check
    cr_msg = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    cr_abs = re.sub(r"<[^>]+>", "", cr_msg.get("abstract") or "").strip()
    authors = cr_msg.get("author") or []
    policy_affils = [
        " ".join(af.get("name", "") for af in (a.get("affiliation") or []))
        for a in authors
        if any("policy" in (af.get("name", "").lower()) for af in (a.get("affiliation") or []))
    ]
    crossref_audit = {
        "doi": cr_msg.get("DOI"),
        "title": (cr_msg.get("title") or [""])[0],
        "container_title": (cr_msg.get("container-title") or [""])[0],
        "type": cr_msg.get("type"),
        "published_date_parts": (cr_msg.get("published") or {}).get("date-parts"),
        "reference_count": cr_msg.get("reference-count"),
        "is_referenced_by_count": cr_msg.get("is-referenced-by-count"),
        "author_count": len(authors),
        "has_science_policy_office_author": len(policy_affils) > 0,
        "has_abstract": bool(cr_abs),
    }

    # 2. OpenAlex check + 6-pillar agenda parsing
    oa_raw = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    inv = oa_raw.get("abstract_inverted_index") or {}
    words = {pos: word for word, poss in inv.items() for pos in poss}
    oa_abs = " ".join(words[i] for i in sorted(words))
    pillars = re.findall(r"\(([ivx]+)\)\s+([^:]+):", oa_abs)
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "primary_topic": (oa_raw.get("primary_topic") or {}).get("display_name"),
        "enumerated_grand_challenge_pillars": [{"numeral": n, "topic": t.strip()} for n, t in pillars],
        "mentions_funding_and_national_prioritization": "available funding and national prioritization" in oa_abs.lower(),
    }

    # 3. World Bank Open Data global cereal yield baseline (2012-2023)
    wb_raw = fetch_json(
        "https://api.worldbank.org/v2/country/WLD/indicator/AG.YLD.CREL.KG?format=json&date=2012:2023",
        timeout=35,
    )
    rows = wb_raw[1] if isinstance(wb_raw, list) and len(wb_raw) > 1 and isinstance(wb_raw[1], list) else []
    pts = sorted(
        [(r["date"], round(float(r["value"]), 2)) for r in rows if r.get("value") is not None],
        key=lambda x: x[0],
    )
    worldbank_cereal_baseline = {
        "indicator": "AG.YLD.CREL.KG",
        "label": "Cereal yield (kg per hectare)",
        "earliest": {"year": pts[0][0], "value": pts[0][1]} if pts else None,
        "latest": {"year": pts[-1][0], "value": pts[-1][1]} if pts else None,
        "observations": len(pts),
    }

    # 4. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20068"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20068",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_multi_pillar_society_policy_agenda": (
            len(openalex_audit["enumerated_grand_challenge_pillars"]) == 6
            and openalex_audit["mentions_funding_and_national_prioritization"]
        ),
        "very_low_reference_count_policy_doc": (crossref_audit["reference_count"] or 0) <= 15,
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "worldbank_cereal_resolved": worldbank_cereal_baseline["latest"] is not None,
    }

    report = {
        "problem_id": "LIFE-20068",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "worldbank_cereal_baseline": worldbank_cereal_baseline,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = all(loophole_checks.values())
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

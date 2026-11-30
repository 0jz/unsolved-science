#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for HLTH-20064:
"Improving concussion education: consensus from the NCAA-Department of Defense
Mind Matters Research & Education Grand Challenge"
Source paper: Kroshus et al., Br. J. Sports Med. 54(22):1314-1325 (2020),
doi:10.1136/bjsports-2020-102185.

Queries live Crossref REST API and ClinicalTrials.gov v2 REST API (Python 3.12 stdlib only)
across interventional concussion and concussion-education trials to quantify:
  1. Total interventional concussion trials vs. concussion-education trials
  2. Knowledge/attitude/intention quiz surrogate share
  3. Actual reporting/disclosure/care-seeking behavioral outcome share
  4. Removal-from-play / return-to-play compliance share
  5. Cluster-randomized design and >= 1-season / 6-12 month follow-up share

Run:
  python3 submissions/solutions/HLTH-20064/artifacts/jakeybakeypants-baseline-audit-hlth20064.py

Writes jakeybakeypants-baseline-audit-hlth20064-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-hlth20064-spec-audit/1.0"

CROSSREF_DOIS = [
    ("Kroshus et al. (2020, BJSM Mind Matters)", "10.1136/bjsports-2020-102185"),
    ("Patricios et al. (2023, BJSM Amsterdam Consensus)", "10.1136/bjsports-2023-106898"),
]


def fetch_json(url: str) -> Any:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": (msg.get("container-title") or [""])[0],
        "title": (msg.get("title") or [""])[0],
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def ctgov_count(term: str, cond: str = "concussion") -> int:
    params = {
        "query.cond": cond,
        "query.term": term,
        "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        "countTotal": "true",
        "pageSize": "1",
    }
    qs = urllib.parse.urlencode(params)
    data = fetch_json(f"https://clinicaltrials.gov/api/v2/studies?{qs}")
    return int(data.get("totalCount", 0))


def main() -> int:
    print("=" * 84)
    print("HLTH-20064 SPEC AUDIT · LIVE CROSSREF & CLINICALTRIALS.GOV CONCUSSION EDUCATION")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:50s} | {m['year']} | cites={m['is_referenced_by_count']:4d}")

    print("-" * 84)
    print("INTERVENTIONAL CONCUSSION & CONCUSSION-EDUCATION TRIALS (CLINICALTRIALS.GOV v2)")
    n_all_conc = ctgov_count("concussion")
    base_edu = '(education OR educational OR curriculum OR "behavior change" OR training)'
    n_edu = ctgov_count(base_edu)
    n_quiz = ctgov_count(f"{base_edu} AND (knowledge OR attitude OR attitudes OR intention)")
    n_behav = ctgov_count(f'{base_edu} AND ("reporting behavior" OR disclosure OR "care-seeking" OR "care seeking" OR "symptom reporting")')
    n_rtp = ctgov_count(f'{base_edu} AND ("removal from play" OR "return to play" OR "return-to-play")')
    n_cluster = ctgov_count(f"{base_edu} AND cluster")
    n_season = ctgov_count(f'{base_edu} AND (season OR "6 months" OR "12 months" OR "6-month" OR "12-month")')

    stats = {
        "all_interventional_concussion_trials": n_all_conc,
        "concussion_education_trials": n_edu,
        "edu_share_of_concussion_pct": round(100.0 * n_edu / max(n_all_conc, 1), 2),
        "edu_mentioning_knowledge_attitude_intention": n_quiz,
        "edu_knowledge_surrogate_pct": round(100.0 * n_quiz / max(n_edu, 1), 2),
        "edu_mentioning_reporting_or_disclosure_behavior": n_behav,
        "edu_behavioral_disclosure_pct": round(100.0 * n_behav / max(n_edu, 1), 2),
        "edu_mentioning_removal_or_rtp_compliance": n_rtp,
        "edu_rtp_compliance_pct": round(100.0 * n_rtp / max(n_edu, 1), 2),
        "edu_cluster_randomized_mention": n_cluster,
        "edu_cluster_randomized_pct": round(100.0 * n_cluster / max(n_edu, 1), 2),
        "edu_season_or_6_12mo_followup": n_season,
        "edu_season_or_6_12mo_pct": round(100.0 * n_season / max(n_edu, 1), 2),
    }

    print(f"  All interventional concussion trials: {n_all_conc:4d} | Education trials: {n_edu:4d} ({stats['edu_share_of_concussion_pct']:.1f}%)")
    print(f"    Knowledge/attitude/intention mention:      {n_quiz:4d} ({stats['edu_knowledge_surrogate_pct']:.1f}%)")
    print(f"    Reporting/disclosure/care-seeking behavior:{n_behav:4d} ({stats['edu_behavioral_disclosure_pct']:.1f}%)")
    print(f"    Removal-from-play / RTP compliance:        {n_rtp:4d} ({stats['edu_rtp_compliance_pct']:.1f}%)")
    print(f"    Cluster-randomized mention:                {n_cluster:4d} ({stats['edu_cluster_randomized_pct']:.1f}%)")
    print(f"    Season / 6-12 month follow-up mention:     {n_season:4d} ({stats['edu_season_or_6_12mo_pct']:.1f}%)")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20064",
        "crossref_literature": lit,
        "clinicaltrials_concussion_education": stats,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20064-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (n_edu > 0 and len(lit) == len(CROSSREF_DOIS)) else 1


if __name__ == "__main__":
    raise SystemExit(main())

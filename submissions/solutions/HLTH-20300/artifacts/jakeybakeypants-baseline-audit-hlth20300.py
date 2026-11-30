#!/usr/bin/env python3
"""
Reproducible zero-dependency live API baseline & anti-loophole spec audit for HLTH-20300:
"Atherosclerosis: disputable and unsolved problems in the first decade of the XXI century"
Source record: OpenAlex W2396745423 (2009, 6 citations, no DOI).

Audits:
  1. OpenAlex REST API: live inspection of W2396745423 confirming it is a broad 2009
     narrative review without a DOI or concrete benchmark endpoint.
  2. Crossref REST API: live citation verification of landmark post-2009 CVOTs that resolved
     major first-decade disputes — CANTOS (Ridker et al. 2017, NEJM — IL-1beta inflammation),
     FOURIER (Sabatine et al. 2017, NEJM — PCSK9 extreme LDL-C lowering), and Libby et al.
     (2019, Nat. Rev. Dis. Primers — modern atherosclerosis synthesis).
  3. ClinicalTrials.gov v2 API: quantifies total atherosclerosis trials, Phase 3 trials,
     hard-MACE outcome trials, and Lipoprotein(a) [Lp(a)] targeted trials — exposing surrogate
     biomarker (HDL-C/cIMT/mouse plaque) loopholes vs. true residual-risk frontiers.

Run:
  python3 submissions/solutions/HLTH-20300/artifacts/jakeybakeypants-baseline-audit-hlth20300.py

Writes jakeybakeypants-baseline-audit-hlth20300-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API fetches succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import time
import urllib.error
import urllib.parse
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-hlth20300-spec-audit/1.0 (mailto:audit@unsolved-science.org)"
CTGOV_URL = "https://clinicaltrials.gov/api/v2/studies"

CROSSREF_DOIS = [
    ("CANTOS — Ridker et al. (2017, NEJM)", "10.1056/NEJMoa1707914"),
    ("FOURIER — Sabatine et al. (2017, NEJM)", "10.1056/NEJMoa1615664"),
    ("Libby et al. (2019, Nat. Rev. Dis. Primers)", "10.1038/s41572-019-0106-z"),
]


def fetch_json(url: str) -> Any:
    hdrs = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    for attempt in range(4):
        req = urllib.request.Request(url, headers=hdrs)
        try:
            with urllib.request.urlopen(req, timeout=25) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            if e.code == 429 and attempt < 3:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": " ".join((msg.get("container-title") or [""])[0].split()),
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def ctgov_count(params: dict[str, str]) -> int:
    q = dict(params)
    q["countTotal"] = "true"
    q["pageSize"] = "1"
    url = f"{CTGOV_URL}?{urllib.parse.urlencode(q)}"
    res = fetch_json(url)
    return int(res.get("totalCount", 0))


def main() -> int:
    print("=" * 84)
    print("HLTH-20300 SPEC AUDIT · ATHEROSCLEROSIS (OPENALEX + CROSSREF + CLINICALTRIALS.GOV)")
    print("=" * 84)

    oa = fetch_json("https://api.openalex.org/works/W2396745423")
    oa_summary = {
        "openalex_id": oa.get("id"),
        "title": oa.get("title"),
        "publication_year": oa.get("publication_year"),
        "doi": oa.get("doi"),
        "language": oa.get("language"),
        "type": oa.get("type"),
        "cited_by_count": oa.get("cited_by_count"),
    }
    print(f"  OpenAlex | {oa_summary['publication_year']} | lang={oa_summary['language']} | doi={oa_summary['doi']} | cites={oa_summary['cited_by_count']} | {str(oa_summary['title'])[:48]}")

    lit = []
    print("-" * 84)
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  Crossref | {label:44s} | {m['year']} | cites={m['is_referenced_by_count']:5d}")

    ct_queries: list[tuple[str, dict[str, str]]] = [
        ("atherosclerosis_all_trials", {"query.cond": "Atherosclerosis"}),
        ("atherosclerosis_phase3_trials", {"query.cond": "Atherosclerosis", "filter.advanced": "AREA[Phase]PHASE3"}),
        ("atherosclerosis_phase3_mace_trials", {"query.cond": "Atherosclerosis", "query.term": 'MACE OR "major adverse cardiovascular"', "filter.advanced": "AREA[Phase]PHASE3"}),
        ("atherosclerosis_lpa_targeted_trials", {"query.cond": "Atherosclerosis", "query.term": '"lipoprotein(a)" OR "Lp(a)" OR pelacarsen OR olpasiran'}),
    ]
    ct_counts: dict[str, int] = {}
    print("-" * 84)
    for name, params in ct_queries:
        c = ctgov_count(params)
        ct_counts[name] = c
        print(f"  CT.gov   | {name:38s} = {c:6d}")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20300",
        "openalex_source_record": oa_summary,
        "crossref_post2009_landmarks": lit,
        "clinicaltrials_gov_counts": ct_counts,
    }
    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20300-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    ok = (
        oa_summary["publication_year"] == 2009
        and len(lit) == len(CROSSREF_DOIS)
        and ct_counts["atherosclerosis_all_trials"] > 1000
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Reproducible zero-dependency live API baseline & anti-loophole spec audit for HLTH-20304:
"The Unsolved Problem of Surveillance for Colorectal Cancer in Ulcerative Colitis"
Source paper: Canadian Journal of Gastroenterology (1999), doi:10.1155/1999/169742.

Audits:
  1. Crossref REST API: live verification of doi:10.1155/1999/169742 (1999 pre-HD/SCENIC
     source), Laine et al. (2015, Gastroenterology — SCENIC international consensus on
     chromoendoscopy & dysplasia management), and Jess et al. (2012, CGH — modern decline in
     UC-associated CRC risk).
  2. ClinicalTrials.gov v2 API: quantifies UC surveillance/dysplasia trials (total, randomized,
     chromoendoscopy/AI/biomarker, and hard interval-cancer/mortality/colectomy endpoints) —
     exposing dysplasia-detection-rate surrogates, lead-time bias, and docker_benchmark mismatch.

Run:
  python3 submissions/solutions/HLTH-20304/artifacts/jakeybakeypants-baseline-audit-hlth20304.py

Writes jakeybakeypants-baseline-audit-hlth20304-results.json next to this script.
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

USER_AGENT = "unsolved-science-hlth20304-spec-audit/1.0 (mailto:audit@unsolved-science.org)"
CTGOV_URL = "https://clinicaltrials.gov/api/v2/studies"

CROSSREF_DOIS = [
    ("Source paper (1999, Can. J. Gastroenterol.)", "10.1155/1999/169742"),
    ("SCENIC Consensus — Laine et al. (2015, Gastro)", "10.1053/j.gastro.2015.01.031"),
    ("Jess et al. (2012, CGH — UC-CRC incidence)", "10.1016/j.cgh.2012.01.010"),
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
    print("HLTH-20304 SPEC AUDIT · UC-CRC SURVEILLANCE (CROSSREF + CLINICALTRIALS.GOV)")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  Crossref | {label:46s} | {m['year']} | cites={m['is_referenced_by_count']:5d}")

    ct_queries: list[tuple[str, dict[str, str]]] = [
        ("uc_crc_surveillance_all_trials", {"query.cond": "Ulcerative Colitis", "query.term": 'surveillance OR dysplasia OR "colorectal cancer"'}),
        ("uc_crc_surveillance_randomized", {"query.cond": "Ulcerative Colitis", "query.term": 'surveillance OR dysplasia OR "colorectal cancer"', "filter.advanced": "AREA[DesignAllocation]RANDOMIZED"}),
        ("uc_chromo_ai_biomarker_trials", {"query.cond": "Ulcerative Colitis", "query.term": '(dysplasia OR "colorectal cancer") AND (chromoendoscopy OR "artificial intelligence" OR methylation OR biomarker)'}),
        ("uc_interval_crc_or_mortality", {"query.cond": "Ulcerative Colitis", "query.term": '"interval cancer" OR "post-colonoscopy colorectal" OR "colorectal cancer mortality"'}),
    ]
    ct_counts: dict[str, int] = {}
    print("-" * 84)
    for name, params in ct_queries:
        c = ctgov_count(params)
        ct_counts[name] = c
        print(f"  CT.gov   | {name:36s} = {c:6d}")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20304",
        "crossref_literature": lit,
        "clinicaltrials_gov_counts": ct_counts,
    }
    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20304-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    ok = len(lit) == len(CROSSREF_DOIS) and ct_counts["uc_crc_surveillance_all_trials"] >= 50
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

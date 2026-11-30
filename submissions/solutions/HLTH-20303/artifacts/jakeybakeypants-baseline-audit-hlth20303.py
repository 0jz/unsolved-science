#!/usr/bin/env python3
"""
Reproducible zero-dependency live API baseline & anti-loophole spec audit for HLTH-20303:
"Cold Intolerance in the Hand - An Unsolved Problem"
Source paper: British Journal of Hand Therapy (1999), doi:10.1177/175899839900400104.

Audits:
  1. Crossref REST API: live verification of doi:10.1177/175899839900400104 (1999 source)
     and Irwin et al. (1997, J. Hand Surg. Br., doi:10.1016/s0266-7681(97)80392-0 —
     Cold Intolerance Symptom Severity [CISS] questionnaire).
  2. ClinicalTrials.gov v2 API: contrasts the extreme scarcity of clinical trials for
     post-traumatic hand cold intolerance (total & randomized) against Raynaud's phenomenon
     trials — exposing why Raynaud vasodilator results cannot be conflated with neuropathic
     post-traumatic cold intolerance and why a docker_benchmark tier is mismatched.

Run:
  python3 submissions/solutions/HLTH-20303/artifacts/jakeybakeypants-baseline-audit-hlth20303.py

Writes jakeybakeypants-baseline-audit-hlth20303-results.json next to this script.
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

USER_AGENT = "unsolved-science-hlth20303-spec-audit/1.0 (mailto:audit@unsolved-science.org)"
CTGOV_URL = "https://clinicaltrials.gov/api/v2/studies"

CROSSREF_DOIS = [
    ("Source paper (1999, Br. J. Hand Ther.)", "10.1177/175899839900400104"),
    ("Irwin et al. (1997, J. Hand Surg. Br. — CISS)", "10.1016/s0266-7681(97)80392-0"),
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
    print("HLTH-20303 SPEC AUDIT · COLD INTOLERANCE IN THE HAND (CROSSREF + CT.GOV)")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  Crossref | {label:46s} | {m['year']} | cites={m['is_referenced_by_count']:5d}")

    ct_queries: list[tuple[str, dict[str, str]]] = [
        ("hand_cold_intolerance_all_trials", {"query.term": '"cold intolerance" AND hand'}),
        ("hand_cold_intolerance_randomized", {"query.term": '"cold intolerance" AND hand', "filter.advanced": "AREA[DesignAllocation]RANDOMIZED"}),
        ("hand_cold_intolerance_ciss_or_obj", {"query.term": '"cold intolerance" AND hand AND (CISS OR thermography OR "laser Doppler" OR "cold stress")'}),
        ("raynaud_phenomenon_all_trials", {"query.cond": "Raynaud"}),
    ]
    ct_counts: dict[str, int] = {}
    print("-" * 84)
    for name, params in ct_queries:
        c = ctgov_count(params)
        ct_counts[name] = c
        print(f"  CT.gov   | {name:36s} = {c:6d}")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20303",
        "crossref_literature": lit,
        "clinicaltrials_gov_counts": ct_counts,
    }
    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20303-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    ok = len(lit) == len(CROSSREF_DOIS) and ct_counts["raynaud_phenomenon_all_trials"] >= 50
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

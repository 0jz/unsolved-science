#!/usr/bin/env python3
"""
Reproducible zero-dependency live API baseline & anti-loophole spec audit for HLTH-20302:
"The Twin-Twin Transfusion Syndrome - An Unsolved Problem"
Source paper: Thieme (2002), doi:10.1055/s-2002-25193.

Audits:
  1. Crossref REST API: live verification of doi:10.1055/s-2002-25193 (2002 pre-Eurofetus
     source review), Senat et al. (2004, NEJM — Eurofetus RCT establishing fetoscopic laser),
     and Slaghekke et al. (2014, Lancet — Solomon RCT cutting recurrent TTTS/TAPS).
  2. ClinicalTrials.gov v2 API: quantifies total TTTS trials, randomized trials, trials
     tracking 2-year neurodevelopmental outcomes (Bayley/CP), and Stage I / PPROM trials —
     exposing short-term live-birth survival loopholes vs. NDI-free dual-twin survival.

Run:
  python3 submissions/solutions/HLTH-20302/artifacts/jakeybakeypants-baseline-audit-hlth20302.py

Writes jakeybakeypants-baseline-audit-hlth20302-results.json next to this script.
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

USER_AGENT = "unsolved-science-hlth20302-spec-audit/1.0 (mailto:audit@unsolved-science.org)"
CTGOV_URL = "https://clinicaltrials.gov/api/v2/studies"

CROSSREF_DOIS = [
    ("Source paper (2002, pre-Eurofetus)", "10.1055/s-2002-25193"),
    ("Eurofetus RCT — Senat et al. (2004, NEJM)", "10.1056/NEJMoa032597"),
    ("Solomon RCT — Slaghekke et al. (2014, Lancet)", "10.1016/S0140-6736(13)62419-8"),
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
    print("HLTH-20302 SPEC AUDIT · TWIN-TWIN TRANSFUSION SYNDROME (CROSSREF + CT.GOV)")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  Crossref | {label:46s} | {m['year']} | cites={m['is_referenced_by_count']:5d}")

    ct_queries: list[tuple[str, dict[str, str]]] = [
        ("ttts_all_trials", {"query.cond": "Twin-Twin Transfusion Syndrome"}),
        ("ttts_randomized_trials", {"query.cond": "Twin-Twin Transfusion Syndrome", "filter.advanced": "AREA[DesignAllocation]RANDOMIZED"}),
        ("ttts_neurodevelopment_trials", {"query.cond": "Twin-Twin Transfusion Syndrome", "query.term": 'neurodevelopment OR Bayley OR "cerebral palsy"'}),
        ("ttts_stage1_or_pprom_trials", {"query.cond": "Twin-Twin Transfusion Syndrome", "query.term": '"Stage I" OR PPROM OR preterm'}),
    ]
    ct_counts: dict[str, int] = {}
    print("-" * 84)
    for name, params in ct_queries:
        c = ctgov_count(params)
        ct_counts[name] = c
        print(f"  CT.gov   | {name:34s} = {c:6d}")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20302",
        "crossref_literature": lit,
        "clinicaltrials_gov_counts": ct_counts,
    }
    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20302-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    ok = len(lit) == len(CROSSREF_DOIS) and ct_counts["ttts_all_trials"] >= 10
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

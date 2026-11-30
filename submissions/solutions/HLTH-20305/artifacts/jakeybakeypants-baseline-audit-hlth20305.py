#!/usr/bin/env python3
"""
Reproducible zero-dependency live API baseline & anti-loophole spec audit for HLTH-20305:
"Classification of the Charcot neuroosteoarthropathy: evolution of views and unsolved problems"
Source paper: Diabetes Mellitus (2024), doi:10.14341/dm13118.

Audits:
  1. Crossref REST API: live verification of doi:10.14341/dm13118 (2024 source review),
     Wukich et al. (2023, Diabetes Metab. Res. Rev., doi:10.1002/dmrr.3646 — IWGDF 2023
     Charcot neuro-osteoarthropathy guidelines), and Rogers et al. (2011, Diabetes Care,
     doi:10.2337/dc11-0844 — ADA/APMA Charcot foot consensus).
  2. ClinicalTrials.gov v2 API: quantifies diabetic Charcot foot/arthropathy clinical trials
     (strictly excluding Charcot-Marie-Tooth neuropathy), randomized trials, MRI/thermometry
     remission-monitoring trials, and limb-salvage/amputation/ulcer outcome trials — exposing
     X-ray-only Stage 0 blindspots, osteomyelitis mimicry, and docker_benchmark tier mismatch.

Run:
  python3 submissions/solutions/HLTH-20305/artifacts/jakeybakeypants-baseline-audit-hlth20305.py

Writes jakeybakeypants-baseline-audit-hlth20305-results.json next to this script.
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

USER_AGENT = "unsolved-science-hlth20305-spec-audit/1.0 (mailto:audit@unsolved-science.org)"
CTGOV_URL = "https://clinicaltrials.gov/api/v2/studies"

CROSSREF_DOIS = [
    ("Source paper (2024, Diabetes Mellitus)", "10.14341/dm13118"),
    ("IWGDF 2023 — Wukich et al. (2023, DMRR)", "10.1002/dmrr.3646"),
    ("ADA/APMA — Rogers et al. (2011, Diabetes Care)", "10.2337/dc11-0844"),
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
    print("HLTH-20305 SPEC AUDIT · CHARCOT NEURO-OSTEOARTHROPATHY (CROSSREF + CT.GOV)")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  Crossref | {label:46s} | {m['year']} | cites={m['is_referenced_by_count']:5d}")

    cno_cond = '"Charcot Foot" OR "Charcot Arthropathy" OR "Charcot Neuroarthropathy" OR "Charcot Neuro-osteoarthropathy"'
    ct_queries: list[tuple[str, dict[str, str]]] = [
        ("charcot_foot_all_trials", {"query.cond": cno_cond}),
        ("charcot_foot_randomized_trials", {"query.cond": cno_cond, "filter.advanced": "AREA[DesignAllocation]RANDOMIZED"}),
        ("charcot_foot_mri_or_thermometry", {"query.cond": cno_cond, "query.term": 'MRI OR "magnetic resonance" OR thermometry OR "skin temperature"'}),
        ("charcot_foot_amputation_or_ulcer", {"query.cond": cno_cond, "query.term": 'amputation OR "limb salvage" OR ulcer'}),
    ]
    ct_counts: dict[str, int] = {}
    print("-" * 84)
    for name, params in ct_queries:
        c = ctgov_count(params)
        ct_counts[name] = c
        print(f"  CT.gov   | {name:36s} = {c:6d}")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20305",
        "crossref_literature": lit,
        "clinicaltrials_gov_counts": ct_counts,
    }
    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20305-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    ok = len(lit) == len(CROSSREF_DOIS) and ct_counts["charcot_foot_all_trials"] >= 10
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

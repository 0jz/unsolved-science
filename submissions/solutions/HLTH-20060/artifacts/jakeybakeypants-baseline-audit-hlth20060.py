#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for HLTH-20060:
"Non-pharmacological Treatment of Pain: Grand Challenge and Future Opportunities"
Source paper: Front. Pain Res. 2:696783 (2021), doi:10.3389/fpain.2021.696783.

Queries live Crossref REST API and ClinicalTrials.gov v2 REST API (Python 3.12 stdlib only)
across five major non-pharmacological chronic-pain modalities:
  - Cognitive Behavioral Therapy (CBT)
  - Acupuncture
  - TENS / Neuromodulation
  - Virtual Reality (VR)
  - Exercise Therapy

For each modality in interventional chronic-pain trials, audits:
  1. Total registered interventional trials
  2. Double/triple/quadruple-blinded or sham-controlled share (blinding scarcity)
  3. Durability share mentioning >= 6-12 month follow-up
  4. Opioid-sparing endpoint share (mentioning opioid reduction/consumption)
  5. Functional-disability endpoint share (ODI, RMDQ, BPI interference, or physical function)

Run:
  python3 submissions/solutions/HLTH-20060/artifacts/jakeybakeypants-baseline-audit-hlth20060.py

Writes jakeybakeypants-baseline-audit-hlth20060-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-hlth20060-spec-audit/1.0"

CROSSREF_DOIS = [
    ("Source paper (2021, Front. Pain Res.)", "10.3389/fpain.2021.696783"),
    ("Dworkin et al. IMMPACT (2005, Pain)", "10.1016/j.pain.2004.09.012"),
]

MODALITIES = [
    ("CBT", '("cognitive behavioral therapy" OR "cognitive behavioural therapy")'),
    ("Acupuncture", "acupuncture"),
    ("TENS / Neuromodulation", '(TENS OR "transcutaneous electrical nerve stimulation" OR neuromodulation)'),
    ("Virtual Reality", '"virtual reality"'),
    ("Exercise Therapy", '("exercise therapy" OR "aerobic exercise" OR "resistance training")'),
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


def ctgov_count(term: str, extra_filter: str = "") -> int:
    adv = "AREA[StudyType]INTERVENTIONAL"
    if extra_filter:
        adv += f" AND {extra_filter}"
    params = {
        "query.cond": '"chronic pain"',
        "query.term": term,
        "filter.advanced": adv,
        "countTotal": "true",
        "pageSize": "1",
    }
    qs = urllib.parse.urlencode(params)
    data = fetch_json(f"https://clinicaltrials.gov/api/v2/studies?{qs}")
    return int(data.get("totalCount", 0))


def main() -> int:
    print("=" * 84)
    print("HLTH-20060 SPEC AUDIT · LIVE CROSSREF & CLINICALTRIALS.GOV CHRONIC PAIN AUDIT")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:40s} | {m['year']} | cites={m['is_referenced_by_count']:5d}")

    print("-" * 84)
    print("CHRONIC PAIN NON-PHARMACOLOGICAL INTERVENTIONAL TRIALS (CLINICALTRIALS.GOV v2)")
    modality_rows: list[dict[str, Any]] = []
    tot_all = 0
    tot_sham = 0
    tot_long = 0
    tot_opioid = 0

    for name, q in MODALITIES:
        n_tot = ctgov_count(q)
        n_sham = ctgov_count(f"{q} AND (sham OR placebo)")
        n_long = ctgov_count(f'{q} AND ("6 months" OR "12 months" OR "6-month" OR "12-month")')
        n_opioid = ctgov_count(f"{q} AND opioid")
        n_func = ctgov_count(f'{q} AND ("Oswestry" OR "Roland-Morris" OR "Brief Pain Inventory" OR "physical function")')

        tot_all += n_tot
        tot_sham += n_sham
        tot_long += n_long
        tot_opioid += n_opioid

        row = {
            "modality": name,
            "total_trials": n_tot,
            "sham_or_placebo_trials": n_sham,
            "sham_or_placebo_pct": round(100.0 * n_sham / max(n_tot, 1), 2),
            "long_term_6_12mo_trials": n_long,
            "long_term_6_12mo_pct": round(100.0 * n_long / max(n_tot, 1), 2),
            "opioid_endpoint_trials": n_opioid,
            "opioid_endpoint_pct": round(100.0 * n_opioid / max(n_tot, 1), 2),
            "validated_function_trials": n_func,
            "validated_function_pct": round(100.0 * n_func / max(n_tot, 1), 2),
        }
        modality_rows.append(row)
        print(
            f"  {name:22s} | N={n_tot:4d} | sham={row['sham_or_placebo_pct']:5.1f}% | "
            f"6-12mo={row['long_term_6_12mo_pct']:5.1f}% | opioid={row['opioid_endpoint_pct']:5.1f}% | "
            f"func={row['validated_function_pct']:5.1f}%"
        )

    pooled = {
        "pooled_total_trials": tot_all,
        "pooled_sham_or_placebo_pct": round(100.0 * tot_sham / max(tot_all, 1), 2),
        "pooled_long_term_6_12mo_pct": round(100.0 * tot_long / max(tot_all, 1), 2),
        "pooled_opioid_endpoint_pct": round(100.0 * tot_opioid / max(tot_all, 1), 2),
    }
    print("-" * 84)
    print(
        f"Pooled across 5 modalities (N={tot_all}): "
        f"sham/placebo={pooled['pooled_sham_or_placebo_pct']:.1f}% | "
        f"6-12mo follow-up={pooled['pooled_long_term_6_12mo_pct']:.1f}% | "
        f"opioid mention={pooled['pooled_opioid_endpoint_pct']:.1f}%"
    )

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20060",
        "crossref_literature": lit,
        "modality_audit": modality_rows,
        "pooled_summary": pooled,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20060-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (tot_all > 0 and len(lit) == len(CROSSREF_DOIS)) else 1


if __name__ == "__main__":
    raise SystemExit(main())

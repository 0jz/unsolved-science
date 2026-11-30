#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for HLTH-20039:
"Anticancer drug development: the grand challenges"
Source paper: Nat. Rev. Drug Discov. 9(4):253-254 (2010), doi:10.1038/nrd3144.

Queries live Crossref REST API and ClinicalTrials.gov v2 REST API (Python 3.12 stdlib only)
across interventional oncology drug trials by clinical phase (Phase I, Phase II, Phase III):
  - Total registered trials, COMPLETED vs. TERMINATED/WITHDRAWN counts, and exact
    termination/withdrawal attrition rates per phase.
  - Phase III oncology drug trial endpoint breakdown: trials mentioning Overall Survival
    (OS) vs. Progression-Free Survival (PFS) vs. Quality of Life (QoL), quantifying
    surrogate-endpoint reliance and translational attrition.

Run:
  python3 submissions/solutions/HLTH-20039/artifacts/jakeybakeypants-baseline-audit-hlth20039.py

Writes jakeybakeypants-baseline-audit-hlth20039-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-hlth20039-spec-audit/1.0"

CROSSREF_DOIS = [
    ("Nature Reviews Drug Discovery (2010)", "10.1038/nrd3144"),
    ("Wong, Siah & Lo (2019, Biostatistics)", "10.1093/biostatistics/kxx069"),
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


def ctgov_count(
    cond: str = "cancer",
    term: str | None = None,
    phase: str | None = None,
    statuses: list[str] | None = None,
) -> int:
    params: dict[str, str] = {
        "query.cond": cond,
        "filter.advanced": "AREA[StudyType]INTERVENTIONAL AND AREA[InterventionType]DRUG",
        "countTotal": "true",
        "pageSize": "1",
    }
    if phase:
        params["filter.advanced"] += f" AND AREA[Phase]{phase}"
    if term:
        params["query.term"] = term
    if statuses:
        params["filter.overallStatus"] = ",".join(statuses)
    qs = urllib.parse.urlencode(params)
    data = fetch_json(f"https://clinicaltrials.gov/api/v2/studies?{qs}")
    return int(data.get("totalCount", 0))


def main() -> int:
    print("=" * 82)
    print("HLTH-20039 SPEC AUDIT · LIVE CROSSREF & CLINICALTRIALS.GOV ONCOLOGY ATTRITION")
    print("=" * 82)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:40s} | {m['year']} | cites={m['is_referenced_by_count']:4d} | {m['title'][:45]}")

    print("-" * 82)
    print("ONCOLOGY INTERVENTIONAL DRUG TRIALS BY PHASE (CLINICALTRIALS.GOV v2)")
    phase_stats: dict[str, dict[str, Any]] = {}
    for ph in ("PHASE1", "PHASE2", "PHASE3"):
        total = ctgov_count(phase=ph)
        completed = ctgov_count(phase=ph, statuses=["COMPLETED"])
        terminated = ctgov_count(phase=ph, statuses=["TERMINATED"])
        withdrawn = ctgov_count(phase=ph, statuses=["WITHDRAWN"])
        resolved = completed + terminated + withdrawn
        attrition_pct = round(100.0 * (terminated + withdrawn) / max(resolved, 1), 2)
        phase_stats[ph] = {
            "total_trials": total,
            "completed": completed,
            "terminated": terminated,
            "withdrawn": withdrawn,
            "resolved_total": resolved,
            "terminated_or_withdrawn_pct_of_resolved": attrition_pct,
        }
        print(
            f"  {ph:6s} | total={total:6d} | completed={completed:5d} | "
            f"terminated={terminated:5d} | withdrawn={withdrawn:4d} | "
            f"stopped_share={attrition_pct:5.2f}%"
        )

    p3_total = phase_stats["PHASE3"]["total_trials"]
    p3_os = ctgov_count(phase="PHASE3", term='"overall survival"')
    p3_pfs = ctgov_count(phase="PHASE3", term='"progression-free survival" OR "progression free survival"')
    p3_qol = ctgov_count(phase="PHASE3", term='"quality of life"')
    p3_pfs_no_os = ctgov_count(
        phase="PHASE3",
        term='("progression-free survival" OR "progression free survival") AND NOT "overall survival"',
    )

    p3_endpoints = {
        "phase3_total_drug_trials": p3_total,
        "mentioning_overall_survival": p3_os,
        "mentioning_overall_survival_pct": round(100.0 * p3_os / max(p3_total, 1), 2),
        "mentioning_pfs": p3_pfs,
        "mentioning_pfs_pct": round(100.0 * p3_pfs / max(p3_total, 1), 2),
        "mentioning_pfs_without_os": p3_pfs_no_os,
        "mentioning_qol": p3_qol,
        "mentioning_qol_pct": round(100.0 * p3_qol / max(p3_total, 1), 2),
    }

    print("-" * 82)
    print(
        f"Phase III Oncology Drug Endpoints (N={p3_total}): "
        f"OS={p3_os} ({p3_endpoints['mentioning_overall_survival_pct']:.1f}%) | "
        f"PFS={p3_pfs} ({p3_endpoints['mentioning_pfs_pct']:.1f}%) | "
        f"PFS-without-OS={p3_pfs_no_os} | "
        f"QoL={p3_qol} ({p3_endpoints['mentioning_qol_pct']:.1f}%)"
    )

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20039",
        "crossref_literature": lit,
        "oncology_drug_trials_by_phase": phase_stats,
        "phase3_endpoint_landscape": p3_endpoints,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20039-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (p3_total > 0 and len(lit) == len(CROSSREF_DOIS)) else 1


if __name__ == "__main__":
    raise SystemExit(main())

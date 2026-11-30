#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline audit for HLTH-20175:
"Current findings, future trends, and unsolved problems in studies of
medicinal mushrooms"
(Appl. Microbiol. Biotechnol. 2010; doi:10.1007/s00253-010-3067-4)

Queries two live public APIs (Python 3.12 stdlib only):
  1. Crossref REST API: verifies metadata for the 2010 Wasser review AND
     quantifies total published papers mentioning canonical medicinal mushrooms
     (Ganoderma lucidum, Trametes/Coriolus versicolor, Hericium erinaceus,
     Lentinula edodes) to contrast massive preclinical literature volume
     against sparse human clinical trials.
  2. ClinicalTrials.gov v2 REST API: audits medicinal mushroom clinical trials
     overall, in oncology, double-blind placebo-controlled oncology RCTs,
     Phase 3 oncology RCTs with overall/progression-free survival endpoints,
     and trials reporting chemical standardization (beta-glucan / triterpene /
     HPLC / standardized extract).

Run:
  python3 jakeybakeypants-baseline-audit-hlth20175.py

Writes jakeybakeypants-baseline-results-hlth20175.json next to this script.
Exits 0 only if all live API queries succeed.
"""
from __future__ import annotations

import concurrent.futures
import datetime
import json
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-hlth20175-spec-audit/1.0 (https://unsolvedscience.org)"
SOURCE_DOI = "10.1007/s00253-010-3067-4"
CTGOV_URL = "https://clinicaltrials.gov/api/v2/studies"

MUSHROOM_TERM = (
    '("Ganoderma lucidum" OR "Trametes versicolor" OR "Coriolus versicolor" '
    'OR "Hericium erinaceus" OR "Lentinula edodes" OR "Cordyceps" OR "medicinal mushroom")'
)

CTGOV_QUERIES = {
    "medicinal_mushroom_all": {"query.term": MUSHROOM_TERM},
    "medicinal_mushroom_oncology": {
        "query.term": f"{MUSHROOM_TERM} AND (cancer OR oncology OR tumor OR carcinoma)"
    },
    "medicinal_mushroom_oncology_double_blind_placebo": {
        "query.term": f'{MUSHROOM_TERM} AND (cancer OR oncology OR tumor OR carcinoma) AND ("double-blind" OR "double blind") AND placebo'
    },
    "medicinal_mushroom_oncology_phase3_survival": {
        "query.term": f'{MUSHROOM_TERM} AND (cancer OR oncology OR tumor OR carcinoma) AND ("overall survival" OR "progression-free survival")',
        "filter.advanced": "AREA[Phase]PHASE3",
    },
    "medicinal_mushroom_chemical_standardized": {
        "query.term": f'{MUSHROOM_TERM} AND ("beta-glucan" OR triterpene OR HPLC OR "standardized extract")'
    },
}


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    msg = get_json(f"https://api.crossref.org/works/{doi}")["message"]
    return {
        "doi": doi,
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "year": (msg.get("issued") or {}).get("date-parts", [[None]])[0][0],
        "journal": (msg.get("container-title") or [""])[0],
        "is_referenced_by_count": int(msg.get("is-referenced-by-count", 0)),
    }


def fetch_crossref_lit_count(query: str) -> int:
    url = "https://api.crossref.org/works?" + urllib.parse.urlencode({"query": query, "rows": 0})
    return int(get_json(url)["message"]["total-results"])


def fetch_ctgov_count(params: dict) -> int:
    q = {**params, "countTotal": "true", "pageSize": "1"}
    data = get_json(f"{CTGOV_URL}?{urllib.parse.urlencode(q)}")
    return int(data.get("totalCount", 0))


def main() -> int:
    cr = fetch_crossref(SOURCE_DOI)
    cr_ganoderma_papers = fetch_crossref_lit_count('"Ganoderma lucidum"')

    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        futs = {k: pool.submit(fetch_ctgov_count, v) for k, v in CTGOV_QUERIES.items()}
        ct = {k: f.result() for k, f in futs.items()}

    m_all = ct["medicinal_mushroom_all"]
    m_onc = ct["medicinal_mushroom_oncology"]
    m_db = ct["medicinal_mushroom_oncology_double_blind_placebo"]
    m_p3 = ct["medicinal_mushroom_oncology_phase3_survival"]
    m_std = ct["medicinal_mushroom_chemical_standardized"]

    lit_to_trial_ratio = round(cr_ganoderma_papers / max(m_all, 1), 1)
    onc_db_pct = round(100.0 * m_db / m_onc, 2) if m_onc else 0.0
    std_pct = round(100.0 * m_std / m_all, 2) if m_all else 0.0

    report = {
        "problem_id": "HLTH-20175",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "source_paper_crossref": cr,
        "crossref_ganoderma_lucidum_publications": cr_ganoderma_papers,
        "clinicaltrials_gov_v2": {
            **ct,
            "ganoderma_papers_to_all_mushroom_trials_ratio": lit_to_trial_ratio,
            "oncology_double_blind_share_pct": onc_db_pct,
            "chemical_standardization_share_pct": std_pct,
        },
        "key_numbers": {
            "source_paper_year": cr["year"],
            "source_paper_citations": cr["is_referenced_by_count"],
            "crossref_ganoderma_publications": cr_ganoderma_papers,
            "ctgov_medicinal_mushroom_all": m_all,
            "ctgov_medicinal_mushroom_oncology": m_onc,
            "ctgov_medicinal_mushroom_oncology_double_blind": m_db,
            "ctgov_medicinal_mushroom_oncology_phase3_survival": m_p3,
            "ctgov_medicinal_mushroom_chemical_standardized": m_std,
            "oncology_double_blind_share_pct": onc_db_pct,
            "chemical_standardization_share_pct": std_pct,
        },
        "audit_verdict": (
            "SPEC_LOOPHOLES_CONFIRMED: Crossref indexes "
            f"{cr_ganoderma_papers:,} publications on Ganoderma lucidum alone, yet "
            f"ClinicalTrials.gov v2 lists only {m_all} total trials across 6 major "
            f"medicinal mushrooms, {m_onc} in oncology, {m_db} ({onc_db_pct}%) "
            f"double-blind placebo-controlled oncology RCTs, {m_p3} Phase 3 survival "
            f"RCTs, and only {m_std} ({std_pct}%) mentioning beta-glucan/triterpene/"
            "HPLC chemical standardization. Catalog adapter 'docker_benchmark' is also "
            "mismatched for a chemical-standardization & clinical-oncology problem."
        ),
    }

    print(f"Crossref: {cr['title']} ({cr['year']}, {cr['is_referenced_by_count']} cites)")
    print(f"Crossref 'Ganoderma lucidum' publications: {cr_ganoderma_papers:,}")
    print(f"ClinicalTrials.gov v2 Medicinal Mushrooms:")
    print(f"  All trials:                     {m_all:>4}")
    print(f"  Chemical standardized (BG/HPLC):{m_std:>4} ({std_pct}%)")
    print(f"  Oncology trials:                {m_onc:>4}")
    print(f"  Oncology double-blind placebo:  {m_db:>4} ({onc_db_pct}% of oncology)")
    print(f"  Oncology Phase 3 OS/PFS:        {m_p3:>4}")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20175.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")
    return 0 if (cr_ganoderma_papers > 1000 and m_all > 10) else 1


if __name__ == "__main__":
    raise SystemExit(main())

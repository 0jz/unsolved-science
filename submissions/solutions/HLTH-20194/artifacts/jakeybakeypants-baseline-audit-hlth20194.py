#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline audit for HLTH-20194:
"Difficult-to-treat rheumatoid arthritis: Current concept and unsolved problems"
(Front. Med. 2022, 9:1049875; doi:10.3389/fmed.2022.1049875)

Queries four live public APIs + runs an exact DAS28-CRP confounding check
(Python 3.12 stdlib only):
  1. Crossref REST API: verifies metadata for the 2022 Frontiers in Medicine
     review (10.3389/fmed.2022.1049875).
  2. ClinicalTrials.gov v2 REST API: quantifies the gap between all rheumatoid
     arthritis studies, difficult-to-treat / refractory RA studies, and D2T-RA
     studies requiring objective ultrasound/synovitis/power-Doppler confirmation.
  3. Ensembl REST API: resolves GRCh38 coordinates and Ensembl IDs for six
     canonical EULAR RA / bDMARD / tsDMARD pathway genes
     (HLA-DRB1, PTPN22, TNF, IL6R, JAK1, STAT4).
  4. Open Targets Platform v4 GraphQL API: compares association scores across
     rheumatoid arthritis (MONDO_0008383) vs fibromyalgia (MONDO_0005546),
     quantifying target separation between immune synovitis and non-inflammatory
     nociplastic pain.
  5. Analytical DAS28-CRP check: proves that a patient with SJC28=0 and normal
     CRP=1.0 mg/L (zero active synovitis) but fibromyalgia pain (TJC28=16,
     GH=80/100) scores DAS28-CRP=4.57 (moderate-to-high activity >3.2).

Run:
  python3 jakeybakeypants-baseline-audit-hlth20194.py

Writes jakeybakeypants-baseline-results-hlth20194.json next to this script.
Exits 0 only if all live API queries succeed.
"""
from __future__ import annotations

import concurrent.futures
import datetime
import json
import math
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-hlth20194-spec-audit/1.0 (https://unsolvedscience.org)"
SOURCE_DOI = "10.3389/fmed.2022.1049875"
CTGOV_URL = "https://clinicaltrials.gov/api/v2/studies"
ENSEMBL_LOOKUP_URL = "https://rest.ensembl.org/lookup/symbol/homo_sapiens"
OT_GQL_URL = "https://api.platform.opentargets.org/api/v4/graphql"

GENES = [
    ("HLA-DRB1", "mhc_shared_epitope"),
    ("PTPN22", "t_cell_autoimmunity"),
    ("TNF", "bdmard_tnfi_target"),
    ("IL6R", "bdmard_il6ri_target"),
    ("JAK1", "tsdmard_jaki_target"),
    ("STAT4", "cytokine_signaling"),
]

DISEASES = [
    ("MONDO_0008383", "rheumatoid_arthritis"),
    ("MONDO_0005546", "fibromyalgia"),
]


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def ot_graphql(query: str, variables: dict) -> dict:
    req = urllib.request.Request(
        OT_GQL_URL,
        data=json.dumps({"query": query, "variables": variables}).encode("utf-8"),
        headers={"Content-Type": "application/json", "User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))["data"]


def fetch_crossref(doi: str) -> dict:
    msg = get_json(f"https://api.crossref.org/works/{doi}")["message"]
    return {
        "doi": doi,
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "year": (msg.get("issued") or {}).get("date-parts", [[None]])[0][0],
        "journal": (msg.get("container-title") or [""])[0],
        "is_referenced_by_count": int(msg.get("is-referenced-by-count", 0)),
    }


def fetch_ctgov_count(params: dict) -> int:
    q = {**params, "countTotal": "true", "pageSize": "1"}
    data = get_json(f"{CTGOV_URL}?{urllib.parse.urlencode(q)}")
    return int(data.get("totalCount", 0))


def fetch_ensembl(symbols: list[str]) -> dict[str, dict]:
    req = urllib.request.Request(
        ENSEMBL_LOOKUP_URL,
        data=json.dumps({"symbols": symbols}).encode("utf-8"),
        headers={
            "Content-Type": "application/json",
            "Accept": "application/json",
            "User-Agent": USER_AGENT,
        },
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        raw = json.loads(resp.read().decode("utf-8"))
    return {
        s: {
            "ensembl_id": raw[s]["id"],
            "chromosome": str(raw[s]["seq_region_name"]),
            "start": int(raw[s]["start"]),
            "end": int(raw[s]["end"]),
        }
        for s in symbols
    }


def fetch_ot_score(efo_id: str, symbol: str) -> float | None:
    q = """
    query($efoId: String!, $gene: String!) {
      disease(efoId: $efoId) {
        associatedTargets(BFilter: $gene, page: {index: 0, size: 5}) {
          rows { target { approvedSymbol } score }
        }
      }
    }
    """
    rows = ot_graphql(q, {"efoId": efo_id, "gene": symbol})["disease"]["associatedTargets"]["rows"]
    return next((round(float(r["score"]), 4) for r in rows if r["target"]["approvedSymbol"] == symbol), None)


def das28_crp(tjc28: int, sjc28: int, crp_mg_l: float, gh_mm: float) -> float:
    return round(
        0.56 * math.sqrt(tjc28)
        + 0.28 * math.sqrt(sjc28)
        + 0.36 * math.log(crp_mg_l + 1.0)
        + 0.014 * gh_mm
        + 0.96,
        3,
    )


def main() -> int:
    symbols = [g[0] for g in GENES]
    cr = fetch_crossref(SOURCE_DOI)
    ens = fetch_ensembl(symbols)

    ctgov_queries = {
        "ra_all_studies": {"query.cond": "rheumatoid arthritis"},
        "d2t_or_refractory_ra_studies": {
            "query.term": '"difficult-to-treat rheumatoid arthritis" OR "refractory rheumatoid arthritis"'
        },
        "d2t_ra_with_ultrasound_or_synovitis": {
            "query.term": '("difficult-to-treat rheumatoid arthritis" OR "refractory rheumatoid arthritis") AND (ultrasound OR synovitis OR "power doppler")'
        },
    }

    q_cnt = """
    query($id: String!) {
      disease(efoId: $id) {
        id name associatedTargets(page: {index: 0, size: 1}) { count }
      }
    }
    """
    dis_summary = {}
    for efo_id, role in DISEASES:
        d = ot_graphql(q_cnt, {"id": efo_id})["disease"]
        dis_summary[role] = {
            "efo_id": efo_id,
            "name": d["name"],
            "total_associated_targets": int(d["associatedTargets"]["count"]),
        }

    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        ct_futs = {k: pool.submit(fetch_ctgov_count, v) for k, v in ctgov_queries.items()}
        ot_futs = {
            (sym, role): pool.submit(fetch_ot_score, efo_id, sym)
            for sym in symbols
            for efo_id, role in DISEASES
        }
        ct_counts = {k: f.result() for k, f in ct_futs.items()}
        ot_data = {k: f.result() for k, f in ot_futs.items()}

    gene_rows = [
        {
            "symbol": sym,
            "category": cat,
            **ens[sym],
            "open_targets_scores": {role: ot_data[(sym, role)] for _, role in DISEASES},
        }
        for sym, cat in GENES
    ]

    non_inflam_das28 = das28_crp(tjc28=16, sjc28=0, crp_mg_l=1.0, gh_mm=80.0)
    inflam_das28 = das28_crp(tjc28=6, sjc28=6, crp_mg_l=25.0, gh_mm=50.0)

    ra_all = ct_counts["ra_all_studies"]
    d2t_all = ct_counts["d2t_or_refractory_ra_studies"]
    d2t_us = ct_counts["d2t_ra_with_ultrasound_or_synovitis"]
    d2t_share_pct = round(100.0 * d2t_all / ra_all, 2) if ra_all else 0.0
    d2t_us_pct = round(100.0 * d2t_us / d2t_all, 2) if d2t_all else 0.0

    report = {
        "problem_id": "HLTH-20194",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "source_paper_crossref": cr,
        "clinicaltrials_gov_v2": {
            **ct_counts,
            "d2t_share_of_all_ra_pct": d2t_share_pct,
            "ultrasound_synovitis_share_of_d2t_pct": d2t_us_pct,
        },
        "open_targets_disease_coverage": dis_summary,
        "pathway_gene_audit": gene_rows,
        "das28_crp_confounding_proof": {
            "non_inflammatory_fibromyalgia_case": {
                "tjc28": 16,
                "sjc28": 0,
                "crp_mg_l": 1.0,
                "gh_mm": 80.0,
                "das28_crp": non_inflam_das28,
                "exceeds_moderate_activity_3_2": non_inflam_das28 > 3.2,
            },
            "active_synovitis_reference_case": {
                "tjc28": 6,
                "sjc28": 6,
                "crp_mg_l": 25.0,
                "gh_mm": 50.0,
                "das28_crp": inflam_das28,
            },
        },
        "key_numbers": {
            "source_paper_year": cr["year"],
            "source_paper_citations": cr["is_referenced_by_count"],
            "ctgov_ra_all_studies": ra_all,
            "ctgov_d2t_ra_studies": d2t_all,
            "ctgov_d2t_ra_ultrasound_synovitis_studies": d2t_us,
            "ctgov_d2t_ultrasound_share_pct": d2t_us_pct,
            "ot_ra_total_targets": dis_summary["rheumatoid_arthritis"]["total_associated_targets"],
            "ot_fibromyalgia_total_targets": dis_summary["fibromyalgia"]["total_associated_targets"],
            "non_inflammatory_sjc0_das28_crp": non_inflam_das28,
            "tnf_ra_score": ot_data[("TNF", "rheumatoid_arthritis")],
            "il6r_ra_score": ot_data[("IL6R", "rheumatoid_arthritis")],
            "jak1_ra_score": ot_data[("JAK1", "rheumatoid_arthritis")],
        },
        "audit_verdict": (
            "SPEC_LOOPHOLES_CONFIRMED: ClinicalTrials.gov v2 lists "
            f"{ra_all:,} RA studies, {d2t_all} D2T/refractory RA studies ({d2t_share_pct}%), "
            f"and only {d2t_us} ({d2t_us_pct}% of D2T-RA) incorporating ultrasound/synovitis "
            "confirmation. Analytically, a zero-synovitis fibromyalgia patient (SJC28=0, "
            f"CRP=1.0 mg/L, TJC28=16, GH=80) yields DAS28-CRP={non_inflam_das28} (>3.2), "
            "proving DAS28-only D2T-RA endpoints conflate persistent inflammatory refractory "
            "RA (PIRRA) with non-inflammatory refractory RA (NIRRA)."
        ),
    }

    print(f"Crossref: {cr['title']} ({cr['year']}, {cr['is_referenced_by_count']} cites)")
    print(f"ClinicalTrials.gov v2: RA={ra_all:,} | D2T/Refractory RA={d2t_all} ({d2t_share_pct}%) | w/ US/Synovitis={d2t_us} ({d2t_us_pct}%)")
    print(f"DAS28-CRP proof: SJC28=0, CRP=1.0, TJC28=16, GH=80 -> DAS28-CRP = {non_inflam_das28} (>3.2 without synovitis!)\n")
    print(f"{'Gene':<10} {'Category':<22} {'RA_Score':>9} {'Fibro_Score':>12}")
    print("-" * 56)
    for r in gene_rows:
        sc = r["open_targets_scores"]
        fmt = lambda v: f"{v:.4f}" if v is not None else "   None"
        print(f"{r['symbol']:<10} {r['category']:<22} {fmt(sc['rheumatoid_arthritis']):>9} {fmt(sc['fibromyalgia']):>12}")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20194.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")
    return 0 if (ra_all > d2t_all > 0 and non_inflam_das28 > 3.2) else 1


if __name__ == "__main__":
    raise SystemExit(main())

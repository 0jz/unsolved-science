#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for HLTH-20190:
"Large uremic toxins: an unsolved problem in end-stage kidney disease"
Source paper: Wolley, Jardine & Hutchison, Nephrol. Dial. Transplant. 33(suppl_3):iii6-iii11 (2018),
doi:10.1093/ndt/gfy179.

Queries four live public biomedical APIs (Python 3.12 stdlib only):
  1. Crossref REST API: live bibliographic metadata for Wolley et al. (2018) and the
     CONVINCE high-volume HDF mortality trial (Blankestijn et al., NEJM 2023).
  2. Ensembl REST API + (3) Open Targets Platform v4 GraphQL API: genomic coordinates
     and disease association scores for five canonical middle/large-middle-molecule
     uremic toxins (B2M 11.8 kDa, CST3 13.3 kDa, TNF 17.3 kDa, IL6 21-26 kDa, FGF23 32 kDa)
     relative to the serum albumin retention guardrail (ALB 66.5 kDa).
  4. ClinicalTrials.gov v2 REST API: live counts of registered HDF / medium-cutoff (MCO)
     dialysis trials overall vs. those with hard mortality endpoints vs. MCO-specific
     surrogate-clearance trials, quantifying the surrogate-clearance vs. hard-outcome gap.

Run:
  python3 submissions/solutions/HLTH-20190/artifacts/jakeybakeypants-baseline-audit-hlth20190.py

Writes jakeybakeypants-baseline-audit-hlth20190-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-hlth20190-spec-audit/1.0"

CROSSREF_DOIS = [
    ("Wolley et al. (2018, NDT)", "10.1093/ndt/gfy179"),
    ("Blankestijn et al. (2023, NEJM CONVINCE)", "10.1056/NEJMoa2304820"),
]

# Canonical middle & large middle-molecule uremic toxins (molecular weight in kDa)
TOXINS = [
    ("B2M", 11.8, "middle_molecule"),
    ("CST3", 13.3, "middle_molecule"),
    ("TNF", 17.3, "large_middle_molecule"),
    ("IL6", 24.0, "large_middle_molecule"),
    ("FGF23", 32.0, "large_middle_molecule"),
]
ALBUMIN_GUARDRAIL_KDA = 66.5


def fetch_json(url: str, data: bytes | None = None, headers: dict[str, str] | None = None) -> Any:
    hdrs = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, data=data, headers=hdrs)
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


def fetch_toxin_evidence(symbol: str, mw_kda: float, mw_class: str) -> dict[str, Any]:
    ens = fetch_json(
        f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{symbol}?content-type=application/json"
    )
    ens_id = ens["id"]
    gql = """
    query($id: String!) {
      target(ensemblId: $id) {
        id
        approvedSymbol
        associatedDiseases(page: {index: 0, size: 10}) {
          rows {
            disease { id name }
            score
          }
        }
      }
    }
    """
    ot = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        data=json.dumps({"query": gql, "variables": {"id": ens_id}}).encode("utf-8"),
        headers={"Content-Type": "application/json"},
    )
    rows = ot["data"]["target"]["associatedDiseases"]["rows"]
    renal_cv_hits = [
        {"disease_id": r["disease"]["id"], "disease_name": r["disease"]["name"], "score": round(r["score"], 4)}
        for r in rows
        if any(k in r["disease"]["name"].lower() for k in ("kidney", "renal", "nephro", "cardio", "heart", "vascular", "amyloid", "bone", "inflamm"))
    ]
    top_hit = renal_cv_hits[0] if renal_cv_hits else (
        {"disease_id": rows[0]["disease"]["id"], "disease_name": rows[0]["disease"]["name"], "score": round(rows[0]["score"], 4)}
        if rows else None
    )
    return {
        "symbol": symbol,
        "mw_kda": mw_kda,
        "mw_class": mw_class,
        "ratio_to_albumin_66p5_kda": round(mw_kda / ALBUMIN_GUARDRAIL_KDA, 3),
        "ensembl_id": ens_id,
        "chromosome": str(ens.get("seq_region_name")),
        "top_disease_association": top_hit,
    }


def count_ctgov(query_term: str) -> dict[str, Any]:
    q = urllib.parse.quote(query_term)
    url = f"https://clinicaltrials.gov/api/v2/studies?query.term={q}&countTotal=true&pageSize=3"
    data = fetch_json(url)
    sample = [
        {
            "nct_id": s["protocolSection"]["identificationModule"]["nctId"],
            "status": s["protocolSection"]["statusModule"]["overallStatus"],
            "title": s["protocolSection"]["identificationModule"]["briefTitle"],
        }
        for s in data.get("studies", [])
    ]
    return {"query": query_term, "total_count": data.get("totalCount", 0), "sample_studies": sample}


def main() -> int:
    print("=" * 82)
    print("HLTH-20190 SPEC AUDIT · CROSSREF, ENSEMBL, OPEN TARGETS & CLINICALTRIALS.GOV")
    print("=" * 82)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:40s} | {m['year']} | cites={m['is_referenced_by_count']:4d}")

    print("-" * 82)
    print("CANONICAL LARGE MIDDLE-MOLECULE UREMIC TOXINS (ENSEMBL + OPEN TARGETS v4)")
    toxin_rows = []
    for sym, mw, cls in TOXINS:
        rec = fetch_toxin_evidence(sym, mw, cls)
        toxin_rows.append(rec)
        top = rec["top_disease_association"]
        print(
            f"  {sym:6s} | {mw:4.1f} kDa ({rec['ratio_to_albumin_66p5_kda']:.2f}x ALB) | "
            f"{rec['ensembl_id']} | top={top['disease_name'][:32]} ({top['score']:.4f})"
        )

    print("-" * 82)
    print("CLINICALTRIALS.GOV v2 TRIAL LANDSCAPE (HDF / MCO DIALYSIS)")
    ct_all = count_ctgov('hemodiafiltration OR "medium cutoff" OR "medium cut-off" dialysis')
    ct_all_mort = count_ctgov('(hemodiafiltration OR "medium cutoff" OR "medium cut-off" dialysis) AND mortality')
    ct_mco = count_ctgov('"medium cutoff" OR "medium cut-off" OR Theranova dialysis')
    ct_mco_mort = count_ctgov('("medium cutoff" OR "medium cut-off" OR Theranova) AND dialysis AND mortality')

    all_mort_pct = round(100.0 * ct_all_mort["total_count"] / max(ct_all["total_count"], 1), 2)
    mco_mort_pct = round(100.0 * ct_mco_mort["total_count"] / max(ct_mco["total_count"], 1), 2)
    print(f"  All HDF/MCO dialysis trials:        {ct_all['total_count']:4d} | mentioning mortality: {ct_all_mort['total_count']:3d} ({all_mort_pct:.1f}%)")
    print(f"  Medium-cutoff (MCO/Theranova) only: {ct_mco['total_count']:4d} | mentioning mortality: {ct_mco_mort['total_count']:3d} ({mco_mort_pct:.1f}%)")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20190",
        "albumin_guardrail_kda": ALBUMIN_GUARDRAIL_KDA,
        "crossref_literature": lit,
        "uremic_toxins": toxin_rows,
        "clinicaltrials_landscape": {
            "all_hdf_mco_trials": ct_all,
            "all_hdf_mco_mortality_trials": ct_all_mort,
            "all_hdf_mco_mortality_share_pct": all_mort_pct,
            "mco_only_trials": ct_mco,
            "mco_mortality_trials": ct_mco_mort,
            "mco_mortality_share_pct": mco_mort_pct,
        },
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20190-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(toxin_rows) == len(TOXINS) and ct_all["total_count"] > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())

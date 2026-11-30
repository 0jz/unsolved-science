#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for HLTH-20127:
"Grand Challenges in Allergen Immunotherapy"
Source paper: Front. Allergy 2:710345 (2021), doi:10.3389/falgy.2021.710345.

Queries four live public biomedical APIs (Python 3.12 stdlib only):
  1. Crossref REST API: live metadata for the source Frontiers in Allergy editorial
     (doi:10.3389/falgy.2021.710345) plus landmark OIT benchmarks PALISADE (NEJM 2018)
     and IMPACT (The Lancet 2022).
  2. Ensembl REST API + (3) Open Targets Platform v4 GraphQL API: genomic coordinates
     and allergic-disease association scores for five canonical Type-2 / IgE pathway
     genes (IL4, IL13, IL4R, TSLP, FCER1A).
  4. ClinicalTrials.gov v2 REST API: live counts of interventional Allergen
     Immunotherapy (AIT/OIT/SLIT/SCIT) trials overall vs. those assessing off-therapy
     sustained unresponsiveness (SU) / remission vs. anaphylaxis/epinephrine safety,
     quantifying the transient-desensitization vs. sustained-tolerance gap.

Run:
  python3 submissions/solutions/HLTH-20127/artifacts/jakeybakeypants-baseline-audit-hlth20127.py

Writes jakeybakeypants-baseline-audit-hlth20127-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-hlth20127-spec-audit/1.0"

CROSSREF_DOIS = [
    ("Source paper (2021, Front. Allergy)", "10.3389/falgy.2021.710345"),
    ("PALISADE Group (2018, NEJM)", "10.1056/NEJMoa1812856"),
    ("Jones et al. IMPACT (2022, The Lancet)", "10.1016/S0140-6736(21)02390-4"),
]

GENES = ["IL4", "IL13", "IL4R", "TSLP", "FCER1A"]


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


def fetch_gene_evidence(symbol: str) -> dict[str, Any]:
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
    allergy_hits = [
        {"disease_id": r["disease"]["id"], "disease_name": r["disease"]["name"], "score": round(r["score"], 4)}
        for r in rows
        if any(k in r["disease"]["name"].lower() for k in ("asthma", "allerg", "atopic", "rhinitis", "eczema", "urticaria", "ige"))
    ]
    top_hit = allergy_hits[0] if allergy_hits else (
        {"disease_id": rows[0]["disease"]["id"], "disease_name": rows[0]["disease"]["name"], "score": round(rows[0]["score"], 4)}
        if rows else None
    )
    return {
        "symbol": symbol,
        "ensembl_id": ens_id,
        "chromosome": str(ens.get("seq_region_name")),
        "top_allergy_association": top_hit,
        "allergy_hits_in_top10": len(allergy_hits),
    }


def ctgov_count(term: str) -> int:
    params = {
        "query.term": term,
        "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        "countTotal": "true",
        "pageSize": "1",
    }
    qs = urllib.parse.urlencode(params)
    data = fetch_json(f"https://clinicaltrials.gov/api/v2/studies?{qs}")
    return int(data.get("totalCount", 0))


def main() -> int:
    print("=" * 82)
    print("HLTH-20127 SPEC AUDIT · CROSSREF, ENSEMBL, OPEN TARGETS & CLINICALTRIALS.GOV")
    print("=" * 82)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:40s} | {m['year']} | cites={m['is_referenced_by_count']:4d}")

    print("-" * 82)
    print("TYPE-2 ALLERGY / IgE PATHWAY TARGETS (ENSEMBL REST + OPEN TARGETS v4)")
    gene_rows = []
    for g in GENES:
        rec = fetch_gene_evidence(g)
        gene_rows.append(rec)
        top = rec["top_allergy_association"]
        print(
            f"  {g:7s} | {rec['ensembl_id']} | chr{rec['chromosome']:2s} | "
            f"top_allergy={top['disease_name'][:32]} (score={top['score']:.4f})"
        )

    print("-" * 82)
    print("CLINICALTRIALS.GOV v2 INTERVENTIONAL AIT / OIT / SLIT TRIAL LANDSCAPE")
    base_ait = '("allergen immunotherapy" OR "oral immunotherapy" OR "sublingual immunotherapy" OR "subcutaneous immunotherapy")'
    n_ait = ctgov_count(base_ait)
    n_su = ctgov_count(f'{base_ait} AND ("sustained unresponsiveness" OR "remission" OR "off-therapy")')
    n_anaph = ctgov_count(f'{base_ait} AND ("anaphylaxis" OR "epinephrine")')
    n_oit = ctgov_count('"oral immunotherapy" AND allergy')
    n_oit_su = ctgov_count('"oral immunotherapy" AND allergy AND ("sustained unresponsiveness" OR "remission")')

    su_pct = round(100.0 * n_su / max(n_ait, 1), 2)
    anaph_pct = round(100.0 * n_anaph / max(n_ait, 1), 2)
    oit_su_pct = round(100.0 * n_oit_su / max(n_oit, 1), 2)

    print(f"  All interventional AIT/OIT/SLIT/SCIT trials: {n_ait:4d}")
    print(f"    Mentioning sustained unresponsiveness/remission: {n_su:4d} ({su_pct:.1f}%)")
    print(f"    Mentioning anaphylaxis / epinephrine:            {n_anaph:4d} ({anaph_pct:.1f}%)")
    print(f"  Food/allergy OIT trials: {n_oit:4d} | mentioning SU/remission: {n_oit_su:4d} ({oit_su_pct:.1f}%)")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20127",
        "crossref_literature": lit,
        "type2_allergy_genes": gene_rows,
        "clinicaltrials_ait_landscape": {
            "all_interventional_ait_trials": n_ait,
            "ait_mentioning_sustained_unresponsiveness_or_remission": n_su,
            "ait_su_share_pct": su_pct,
            "ait_mentioning_anaphylaxis_or_epinephrine": n_anaph,
            "ait_anaphylaxis_share_pct": anaph_pct,
            "allergy_oit_trials": n_oit,
            "allergy_oit_mentioning_su_or_remission": n_oit_su,
            "allergy_oit_su_share_pct": oit_su_pct,
        },
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20127-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(gene_rows) == len(GENES) and n_ait > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())

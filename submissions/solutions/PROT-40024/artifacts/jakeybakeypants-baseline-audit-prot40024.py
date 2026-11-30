#!/usr/bin/env python3
"""
Baseline UPR-signaling & translational-safety audit for PROT-40024:
"The Unfolded Protein Response: Detecting and Responding to Fluctuations in
the Protein-Folding Capacity of the Endoplasmic Reticulum"
(Karagoz, Acosta-Alvear & Walter, CSH Perspect. Biol. 2019,
doi:10.1101/cshperspect.a033886).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API:
       - Karagoz, Acosta-Alvear & Walter (2019, 10.1101/cshperspect.a033886)
       - Hetz, Zhang & Kaufman (2020, NRMBC, 10.1038/s41580-020-0250-z)
       - Sidrauski et al. (2013, eLife, 10.7554/eLife.00498, ISRIB)
  2. Ensembl REST API + Open Targets Platform v4 GraphQL across the five core
     UPR sensors/effectors: ERN1 (IRE1a), EIF2AK3 (PERK), ATF6, XBP1, HSPA5 (BiP).
  3. ClinicalTrials.gov REST API v2: audits interventional clinical trials
     targeting ER stress / UPR / IRE1 / PERK / ISRIB, quantifying Phase III
     representation and pancreatic/metabolic/toxicity bottlenecks.

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/PROT-40024/artifacts/jakeybakeypants-baseline-audit-prot40024.py

Writes jakeybakeypants-baseline-audit-prot40024-results.json alongside this script.
Exits 0 only if Crossref, Ensembl, Open Targets v4, and ClinicalTrials.gov v2
all resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-prot40024-spec-audit/1.0"

DOIS = [
    ("Karagoz_Walter_2019_CSH_UPR", "10.1101/cshperspect.a033886"),
    ("Hetz_2020_NRMBC_UPR", "10.1038/s41580-020-0250-z"),
    ("Sidrauski_2013_eLife_ISRIB", "10.7554/eLife.00498"),
]

UPR_GENES = [
    ("ERN1", "ire1a_sensor", "IRE1-alpha ER-stress kinase/endoribonuclease; splices XBP1 mRNA & RIDD"),
    ("EIF2AK3", "perk_sensor", "PERK eIF2-alpha kinase; direct inhibition causes severe pancreatic toxicity"),
    ("ATF6", "atf6_sensor", "ATF6 ER-membrane transcription factor; upregulates ER chaperones/ERAD"),
    ("XBP1", "ire1a_effector", "XBP1s spliced transcription factor; expands ER secretory & folding capacity"),
    ("HSPA5", "er_chaperone_bip", "BiP/GRP78 master ER chaperone & negative regulator of IRE1/PERK/ATF6"),
]


def http_get_json(url: str) -> dict | list:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def http_post_json(url: str, payload: dict) -> dict:
    data = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        headers={"Content-Type": "application/json", "User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_crossref(doi: str) -> dict:
    msg = http_get_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = msg.get("published") or msg.get("issued") or {}
    year = (pub.get("date-parts") or [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": (msg.get("title") or [""])[0],
        "year": year,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def fetch_ensembl(symbol: str) -> dict:
    d = http_get_json(
        f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{symbol}?content-type=application/json"
    )
    return {
        "ensembl_id": d["id"],
        "chromosome": d.get("seq_region_name"),
        "start": d.get("start"),
        "end": d.get("end"),
        "canonical_transcript": d.get("canonical_transcript"),
    }


def fetch_opentargets(ensembl_id: str) -> dict:
    query = """
    query($id: String!) {
      target(ensemblId: $id) {
        id
        approvedSymbol
        tractability { label modality value }
        safetyLiabilities { event }
        associatedDiseases(page: { index: 0, size: 3 }) {
          count
          rows { score disease { id name } }
        }
      }
    }
    """
    t = http_post_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        {"query": query, "variables": {"id": ensembl_id}},
    )["data"]["target"]
    tract = t.get("tractability") or []
    approved = sorted({x["modality"] for x in tract if x.get("label") == "Approved Drug" and x.get("value")})
    safety = sorted({s["event"] for s in (t.get("safetyLiabilities") or []) if s.get("event")})
    assoc = t["associatedDiseases"]
    return {
        "associated_disease_count": assoc["count"],
        "approved_drug_modalities": approved,
        "safety_liability_count": len(safety),
        "top_3_diseases": [
            {"id": r["disease"]["id"], "name": r["disease"]["name"], "score": round(float(r["score"]), 4)}
            for r in assoc["rows"]
        ],
    }


def fetch_upr_trials() -> list[dict]:
    qs = urllib.parse.urlencode({
        "query.term": '"unfolded protein response" OR "ER stress" OR "IRE1" OR "PERK inhibitor" OR "ISRIB"',
        "pageSize": 30,
    })
    studies = http_get_json(f"https://clinicaltrials.gov/api/v2/studies?{qs}").get("studies", [])
    rows = []
    for s in studies:
        ps = s.get("protocolSection", {})
        ident = ps.get("identificationModule", {})
        design = ps.get("designModule", {})
        if design.get("studyType") != "INTERVENTIONAL":
            continue
        phases = design.get("phases") or []
        rows.append({
            "nct_id": ident.get("nctId"),
            "brief_title": ident.get("briefTitle"),
            "phases": phases,
            "is_phase3": "PHASE3" in phases,
            "overall_status": ps.get("statusModule", {}).get("overallStatus"),
        })
    return rows


def main() -> int:
    print("PROT-40024 Live Crossref / Ensembl / Open Targets v4 / ClinicalTrials.gov v2 UPR Audit")
    print("=" * 90)

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:30s} ({v['year']}, cites={v['citation_count_crossref']:4d}): {v['title'][:46]}")

    print("-" * 90)
    genes = []
    for sym, role, desc in UPR_GENES:
        ens = fetch_ensembl(sym)
        ot = fetch_opentargets(ens["ensembl_id"])
        genes.append({"symbol": sym, "role": role, "description": desc, "ensembl": ens, "opentargets_v4": ot})
        top_d = ot["top_3_diseases"][0]["name"] if ot["top_3_diseases"] else ""
        print(
            f"{sym:8s} | {role:16s} | OT_dis={ot['associated_disease_count']:4d} "
            f"| safety={ot['safety_liability_count']:2d} | approved={str(ot['approved_drug_modalities']):8s} | top={top_d[:30]}"
        )

    print("-" * 90)
    trials = fetch_upr_trials()
    n_p3 = sum(1 for t in trials if t["is_phase3"])
    n_term = sum(1 for t in trials if t["overall_status"] == "TERMINATED")
    n_approved = sum(1 for g in genes if g["opentargets_v4"]["approved_drug_modalities"])
    print(f"Interventional UPR/ER-stress clinical trials audited: {len(trials)} | Phase 3={n_p3} | TERMINATED={n_term}")
    print(f"Core UPR genes with approved drugs in Open Targets v4: {n_approved}/{len(genes)}")

    summary = {
        "upr_genes_audited": len(genes),
        "core_upr_genes_with_approved_drugs": n_approved,
        "total_curated_safety_liabilities": sum(g["opentargets_v4"]["safety_liability_count"] for g in genes),
        "ctgov_interventional_upr_trials_audited": len(trials),
        "ctgov_phase3_upr_trials": n_p3,
        "ctgov_terminated_upr_trials": n_term,
        "casp_pdb_rmsd_criteria_valid_for_upr": False,
    }

    report = {
        "problem_id": "PROT-40024",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_literature_baseline": lit,
        "upr_pathway_genes": genes,
        "clinicaltrials_v2_upr_trials": trials,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40024-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(genes) == len(UPR_GENES) and len(trials) > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())

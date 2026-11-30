#!/usr/bin/env python3
"""
Baseline genomic, clinical-trial, and biomarker-confounding audit for HLTH-20462:
"Tumor Mutational Burden as a Potential Biomarker for Immunotherapy in
Pancreatic Cancer: Systematic Review and Still-Open Questions"
(Cancers 13(13):3119, 2021, doi:10.3390/cancers13133119)

Queries four live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of doi:10.3390/cancers13133119.
  2. Ensembl REST API: GRCh38 Ensembl IDs for 4 canonical PDAC drivers
     (KRAS, TP53, CDKN2A, SMAD4) and 4 MMR/hypermutator genes
     (MSH2, MLH1, MSH6, POLE).
  3. Open Targets Platform v4 GraphQL API: target-disease scores in pancreatic
     ductal adenocarcinoma (MONDO_0005184) contrasting canonical MSS PDAC
     drivers against MMR/POLE hypermutators, plus Pembrolizumab (CHEMBL3137343)
     metadata.
  4. ClinicalTrials.gov REST API v2: compares total PDAC + pembrolizumab
     trials, PDAC + TMB trials, and PDAC + TMB explicitly stratified in
     microsatellite-stable (MSS) cohorts (exposing the MSI-H/dMMR confounding
     loophole).

Run:
    python3 jakeybakeypants-baseline-audit-hlth20462.py

Writes jakeybakeypants-baseline-results-hlth20462.json next to this script.
Exits 0 only if all 4 APIs succeed and all 8 genes are audited.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.3390/cancers13133119"
PDAC_ID = "MONDO_0005184"
GENES = [
    ("KRAS", "pdac_driver"),
    ("TP53", "pdac_driver"),
    ("CDKN2A", "pdac_driver"),
    ("SMAD4", "pdac_driver"),
    ("MSH2", "mmr_hypermutator"),
    ("MLH1", "mmr_hypermutator"),
    ("MSH6", "mmr_hypermutator"),
    ("POLE", "mmr_hypermutator"),
]

OT_GENE_QUERY = """
query($id: String!) {
  target(ensemblId: $id) {
    id
    approvedSymbol
    associatedDiseases(page: {index: 0, size: 500}) {
      count
      rows {
        score
        disease { id name }
      }
    }
  }
}
"""

OT_PEMBRO_QUERY = """
query {
  drug(chemblId: "CHEMBL3137343") {
    id
    name
    maximumClinicalStage
    mechanismsOfAction {
      rows { mechanismOfAction targets { approvedSymbol } }
    }
  }
}
"""


def fetch_json(url: str, body: dict | None = None) -> dict:
    headers = {
        "User-Agent": "unsolved-science-hlth20462-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
        "Accept": "application/json",
    }
    data = None
    if body is not None:
        headers["Content-Type"] = "application/json"
        data = json.dumps(body).encode("utf-8")
    req = urllib.request.Request(url, data=data, headers=headers)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = (
        msg.get("published-print")
        or msg.get("published-online")
        or msg.get("issued")
        or {}
    )
    year = (pub.get("date-parts") or [[None]])[0][0]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])
    ]
    return {
        "doi": doi,
        "title": (msg.get("title") or [""])[0],
        "journal": (msg.get("container-title") or [""])[0],
        "year": year,
        "authors": authors,
        "cited_by_count": msg.get("is-referenced-by-count"),
    }


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    paper = fetch_crossref(SOURCE_DOI)

    gene_reports: list[dict] = []
    print(f"HLTH-20462 PDAC TMB Biomarker Baseline Audit ({queried_at})")
    print(f"  Paper: {paper['title']} ({paper['journal']}, {paper['year']}, cites={paper['cited_by_count']})\n")

    for sym, role in GENES:
        ens = fetch_json(
            f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{sym}?content-type=application/json"
        )
        ens_id = ens["id"]
        ot = fetch_json(
            "https://api.platform.opentargets.org/api/v4/graphql",
            body={"query": OT_GENE_QUERY, "variables": {"id": ens_id}},
        )["data"]["target"]
        assoc = ot["associatedDiseases"]
        pdac_score = next(
            (round(float(r["score"]), 4) for r in assoc["rows"] if r["disease"]["id"] == PDAC_ID),
            0.0,
        )
        rec = {
            "symbol": sym,
            "role": role,
            "ensembl_id": ens_id,
            "pdac_opentargets_score": pdac_score,
            "total_associated_diseases": assoc["count"],
        }
        gene_reports.append(rec)
        print(f"  {sym:7s} ({role:16s} | {ens_id}) | PDAC_score={pdac_score:.4f} | total_diseases={assoc['count']}")

    pembro = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        body={"query": OT_PEMBRO_QUERY},
    )["data"]["drug"]

    ct_tmb = fetch_json(
        "https://clinicaltrials.gov/api/v2/studies?query.cond="
        + urllib.parse.quote("Pancreatic Cancer")
        + "&query.term="
        + urllib.parse.quote('"tumor mutational burden" OR TMB')
        + "&pageSize=25&countTotal=true"
    )
    ct_mss = fetch_json(
        "https://clinicaltrials.gov/api/v2/studies?query.cond="
        + urllib.parse.quote("Pancreatic Cancer")
        + "&query.term="
        + urllib.parse.quote('("tumor mutational burden" OR TMB) AND (MSS OR "microsatellite stable")')
        + "&pageSize=25&countTotal=true"
    )
    ct_pembro = fetch_json(
        "https://clinicaltrials.gov/api/v2/studies?query.cond="
        + urllib.parse.quote("Pancreatic Cancer")
        + "&query.intr=pembrolizumab&pageSize=10&countTotal=true"
    )

    tmb_studies = [
        {
            "nct_id": s["protocolSection"]["identificationModule"]["nctId"],
            "status": s["protocolSection"]["statusModule"]["overallStatus"],
            "enrollment": s["protocolSection"].get("designModule", {}).get("enrollmentInfo", {}).get("count"),
            "title": s["protocolSection"]["identificationModule"].get("briefTitle"),
        }
        for s in ct_tmb.get("studies", [])
    ]

    drivers_mean = round(
        sum(r["pdac_opentargets_score"] for r in gene_reports if r["role"] == "pdac_driver") / 4.0,
        4,
    )
    mmr_mean = round(
        sum(r["pdac_opentargets_score"] for r in gene_reports if r["role"] == "mmr_hypermutator") / 4.0,
        4,
    )

    print(
        f"\n  PDAC Open Targets mean score: canonical drivers={drivers_mean:.4f} vs MMR/POLE={mmr_mean:.4f}"
    )
    print(
        f"  ClinicalTrials.gov PDAC: pembrolizumab={ct_pembro.get('totalCount')}, "
        f"TMB={ct_tmb.get('totalCount')}, TMB+MSS_stratified={ct_mss.get('totalCount')}"
    )

    results = {
        "problem_id": "HLTH-20462",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "genes_pdac_audit": gene_reports,
        "pembrolizumab_opentargets": {
            "chembl_id": pembro["id"],
            "name": pembro["name"],
            "stage": pembro["maximumClinicalStage"],
            "targets": [
                t["approvedSymbol"]
                for r in pembro["mechanismsOfAction"]["rows"]
                for t in r.get("targets", [])
            ],
        },
        "clinicaltrials_pdac_tmb": {
            "pdac_pembrolizumab_total": ct_pembro.get("totalCount"),
            "pdac_tmb_total": ct_tmb.get("totalCount"),
            "pdac_tmb_mss_stratified_total": ct_mss.get("totalCount"),
            "tmb_studies": tmb_studies,
        },
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "genes_audited": len(gene_reports),
            "pdac_drivers_mean_ot_score": drivers_mean,
            "mmr_pole_mean_ot_score": mmr_mean,
            "ctgov_pdac_pembrolizumab_trials": ct_pembro.get("totalCount"),
            "ctgov_pdac_tmb_trials": ct_tmb.get("totalCount"),
            "ctgov_pdac_tmb_mss_stratified_trials": ct_mss.get("totalCount"),
            "catalog_misassigned_tier": "tier2_simulation / docker_benchmark (should be tier3_hybrid_lab)",
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_AND_MSI_CONFOUNDED: HLTH-20462 is a 2021 systematic review "
            "misassigned to tier2_simulation/docker_benchmark with no verifier. Live "
            f"ClinicalTrials.gov v2 shows {ct_pembro.get('totalCount')} PDAC pembrolizumab "
            f"trials and {ct_tmb.get('totalCount')} PDAC TMB trials, yet {ct_mss.get('totalCount')} "
            "explicitly stratified for TMB in MSS PDAC—exposing the MSI-H/dMMR confounding loophole."
        ),
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20462.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = (
        paper["year"] == 2021
        and len(gene_reports) == len(GENES)
        and ct_pembro.get("totalCount", 0) > 50
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Baseline clinical-trial, genomic, and pharmacovigilance audit for HLTH-20196:
"Chronic myelogenous leukemia, a still unsolved problem: pitfalls and new
therapeutic possibilities" (Drug Des. Devel. Ther. 2019,
doi:10.2147/dddt.s191303)

Queries four live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of doi:10.2147/dddt.s191303.
  2. Ensembl REST API: GRCh38 coordinates for the Philadelphia chromosome
     t(9;22)(q34;q11) fusion partners BCR (chr22) and ABL1 (chr9).
  3. Open Targets Platform v4 GraphQL API: CML (MONDO_0011996) target count,
     ABL1 associations, Ponatinib (CHEMBL1171837) FAERS arterial-occlusive
     and drug-resistance safety signals, and Asciminib (CHEMBL4208229) STAMP
     allosteric inhibitor mechanism.
  4. ClinicalTrials.gov REST API v2: audits registered CML trials targeting
     Treatment-Free Remission (TFR), T315I resistance, and leukemic stem
     cell (LSC) eradication, including MR4.5 / TFR primary-endpoint coverage.

Run:
    python3 jakeybakeypants-baseline-audit-hlth20196.py

Writes jakeybakeypants-baseline-results-hlth20196.json next to this script.
Exits 0 only if all 4 APIs succeed and live TFR/T315I/LSC counts are > 0.
"""
from __future__ import annotations

from datetime import datetime, timezone
import html
import json
import pathlib
import re
import urllib.parse
import urllib.request

SOURCE_DOI = "10.2147/dddt.s191303"
OT_QUERY = """
query {
  abl1: target(ensemblId: "ENSG00000097007") {
    id
    approvedSymbol
    associatedDiseases(page: {index: 0, size: 5}) { count }
  }
  cml: disease(efoId: "MONDO_0011996") {
    id
    name
    associatedTargets(page: {index: 0, size: 5}) { count }
  }
  ponatinib: drug(chemblId: "CHEMBL1171837") {
    id
    name
    maximumClinicalStage
    adverseEvents(page: {index: 0, size: 10}) {
      count
      rows { name count logLR }
    }
  }
  asciminib: drug(chemblId: "CHEMBL4208229") {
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
        "User-Agent": "unsolved-science-hlth20196-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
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
    raw_title = (msg.get("title") or [""])[0]
    clean_title = re.sub(r"<[^>]+>", "", html.unescape(raw_title)).strip()
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])
    ]
    return {
        "doi": doi,
        "title": clean_title,
        "journal": (msg.get("container-title") or [""])[0],
        "year": year,
        "authors": authors,
        "cited_by_count": msg.get("is-referenced-by-count"),
    }


def ct_query(term: str, page_size: int = 20) -> dict:
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.cond="
        + urllib.parse.quote("Chronic Myeloid Leukemia")
        + "&query.term="
        + urllib.parse.quote(term)
        + f"&pageSize={page_size}&countTotal=true"
    )
    return fetch_json(url)


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    paper = fetch_crossref(SOURCE_DOI)

    # 1. Ensembl REST for BCR and ABL1
    fusion_genes = {}
    for sym in ("BCR", "ABL1"):
        e = fetch_json(
            f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{sym}?content-type=application/json"
        )
        fusion_genes[sym] = {
            "ensembl_id": e["id"],
            "chromosome": e["seq_region_name"],
            "start": e["start"],
            "end": e["end"],
        }

    # 2. Open Targets v4
    ot = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        body={"query": OT_QUERY},
    )["data"]
    pona = ot["ponatinib"]
    asci = ot["asciminib"]
    pona_aes = [
        {"name": r["name"], "faers_count": r["count"], "logLR": round(float(r["logLR"]), 1)}
        for r in pona["adverseEvents"]["rows"]
    ]
    paoe = next((a for a in pona_aes if "peripheral arterial occlusive" in a["name"]), None)

    # 3. ClinicalTrials.gov v2
    ct_tfr = ct_query('"treatment-free remission" OR "treatment free remission"', page_size=50)
    ct_t315i = ct_query("T315I", page_size=20)
    ct_lsc = ct_query('"leukemic stem" OR "leukaemic stem"', page_size=20)

    tfr_studies = ct_tfr.get("studies", [])
    tfr_completed = sum(
        1 for s in tfr_studies if s["protocolSection"]["statusModule"]["overallStatus"] == "COMPLETED"
    )
    tfr_mr45 = sum(
        1
        for s in tfr_studies
        if "mr4.5" in json.dumps(s["protocolSection"].get("outcomesModule", {})).lower()
        or "mr 4.5" in json.dumps(s["protocolSection"].get("outcomesModule", {})).lower()
    )

    results = {
        "problem_id": "HLTH-20196",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "ensembl_bcr_abl1": fusion_genes,
        "opentargets_cml_landscape": {
            "cml_disease_id": ot["cml"]["id"],
            "cml_associated_targets": ot["cml"]["associatedTargets"]["count"],
            "abl1_associated_diseases": ot["abl1"]["associatedDiseases"]["count"],
            "ponatinib_chembl_id": pona["id"],
            "ponatinib_stage": pona["maximumClinicalStage"],
            "ponatinib_significant_faers_aes": pona["adverseEvents"]["count"],
            "ponatinib_top_faers_aes": pona_aes[:6],
            "asciminib_chembl_id": asci["id"],
            "asciminib_stage": asci["maximumClinicalStage"],
            "asciminib_mechanisms": [
                r["mechanismOfAction"] for r in asci["mechanismsOfAction"]["rows"]
            ],
        },
        "clinicaltrials_cml_unsolved_pillars": {
            "tfr_total_trials": ct_tfr.get("totalCount"),
            "tfr_completed_in_first_50": tfr_completed,
            "tfr_referencing_mr45_in_outcomes": tfr_mr45,
            "t315i_resistance_total_trials": ct_t315i.get("totalCount"),
            "leukemic_stem_cell_total_trials": ct_lsc.get("totalCount"),
        },
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "bcr_ensembl_id": fusion_genes["BCR"]["ensembl_id"],
            "abl1_ensembl_id": fusion_genes["ABL1"]["ensembl_id"],
            "cml_ot_associated_targets": ot["cml"]["associatedTargets"]["count"],
            "ponatinib_significant_faers_aes": pona["adverseEvents"]["count"],
            "ponatinib_paod_faers": f"{paoe['faers_count']} (logLR {paoe['logLR']})" if paoe else None,
            "asciminib_stage": asci["maximumClinicalStage"],
            "ctgov_cml_tfr_trials": ct_tfr.get("totalCount"),
            "ctgov_cml_t315i_trials": ct_t315i.get("totalCount"),
            "ctgov_cml_lsc_trials": ct_lsc.get("totalCount"),
            "catalog_misassigned_tier": "tier2_simulation / docker_benchmark (should be tier3_hybrid_lab)",
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_AND_MISASSIGNED_TIER: HLTH-20196 is a 2019 narrative review "
            "misassigned to tier2_simulation/docker_benchmark with no verifier. Live 4-API "
            f"audit confirms active clinical bottlenecks across {ct_tfr.get('totalCount')} TFR, "
            f"{ct_t315i.get('totalCount')} T315I, and {ct_lsc.get('totalCount')} LSC trials plus "
            f"Ponatinib arterial-occlusive toxicity ({pona['adverseEvents']['count']} FAERS AEs), "
            "requiring a quantitative MR4.5 / 24-month TFR & T315I/compound-mutation benchmark (HLTH-20196-B1)."
        ),
    }

    print(f"HLTH-20196 CML Baseline Audit ({queried_at})")
    print(f"  Paper: {paper['title']} ({paper['journal']}, {paper['year']}, cites={paper['cited_by_count']})")
    print(f"  Ensembl t(9;22): BCR={fusion_genes['BCR']['ensembl_id']} (chr{fusion_genes['BCR']['chromosome']}), ABL1={fusion_genes['ABL1']['ensembl_id']} (chr{fusion_genes['ABL1']['chromosome']})")
    print(f"  Open Targets: CML ({ot['cml']['id']}) targets={ot['cml']['associatedTargets']['count']}; Ponatinib FAERS AEs={pona['adverseEvents']['count']} (PAOD={paoe}); Asciminib={asci['maximumClinicalStage']}")
    print(f"  ClinicalTrials.gov CML: TFR={ct_tfr.get('totalCount')} (completed={tfr_completed}, MR4.5_outcomes={tfr_mr45}) | T315I={ct_t315i.get('totalCount')} | LSC={ct_lsc.get('totalCount')}")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20196.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = (
        paper["year"] == 2019
        and fusion_genes["ABL1"]["ensembl_id"] == "ENSG00000097007"
        and ct_tfr.get("totalCount", 0) > 0
        and ct_t315i.get("totalCount", 0) > 0
        and ct_lsc.get("totalCount", 0) > 0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

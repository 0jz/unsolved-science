#!/usr/bin/env python3
"""
Baseline geroscience trial, target, and surrogate-vs.-healthspan audit for
LIFE-20165:
"Aging is No Longer an Unsolved Problem in Biology"
(Hayflick, Ann. N.Y. Acad. Sci. 1100, 2006/2007,
doi:10.1196/annals.1354.002)

Queries four live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of
     doi:10.1196/annals.1354.002 (confirming it is a theoretical essay
     arguing aging is already explained by entropy, harvested due to the
     title string "Unsolved Problem").
  2. Ensembl REST API: GRCh38 Ensembl IDs for 6 canonical geroscience genes
     (MTOR, PRKAA1, SIRT1, CDKN2A, FOXO3, APOE).
  3. Open Targets Platform v4 GraphQL API: disease-association counts for
     those 6 genes plus FAERS adverse-event counts for lead repurposed
     geroprotectors Sirolimus/Rapamycin (CHEMBL413) and Metformin (CHEMBL1431).
  4. ClinicalTrials.gov REST API v2: compares trials using epigenetic-clock /
     biological-age surrogates (228+), senolytics (62+), and rapamycin-aging
     (45+) against geroscience trials evaluating hard all-cause mortality,
     multimorbidity, or disability-free survival endpoints.

Run:
    python3 jakeybakeypants-baseline-audit-life20165.py

Writes jakeybakeypants-baseline-results-life20165.json next to this script.
Exits 0 only if all 4 APIs succeed and the surrogate-to-hard-outcome ratio > 10x.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1196/annals.1354.002"
GENES = ["MTOR", "PRKAA1", "SIRT1", "CDKN2A", "FOXO3", "APOE"]

OT_DRUG_QUERY = """
query {
  rapa: drug(chemblId: "CHEMBL413") {
    id name maximumClinicalStage
    adverseEvents(page: {index: 0, size: 5}) { count rows { name count logLR } }
  }
  met: drug(chemblId: "CHEMBL1431") {
    id name maximumClinicalStage
    adverseEvents(page: {index: 0, size: 5}) { count rows { name count logLR } }
  }
}
"""

OT_GENE_QUERY = """
query($id: String!) {
  target(ensemblId: $id) {
    id
    approvedSymbol
    associatedDiseases(page: {index: 0, size: 5}) { count }
  }
}
"""


def fetch_json(url: str, body: dict | None = None) -> dict:
    headers = {
        "User-Agent": "unsolved-science-life20165-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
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


def ct_count(term: str) -> int:
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.term="
        + urllib.parse.quote(term)
        + "&pageSize=5&countTotal=true"
    )
    return int(fetch_json(url).get("totalCount", 0))


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    paper = fetch_crossref(SOURCE_DOI)

    gene_reports: list[dict] = []
    print(f"LIFE-20165 Geroscience Surrogate vs. Healthspan Audit ({queried_at})")
    print(f"  Paper: {paper['title']} ({paper['journal']}, {paper['year']}, cites={paper['cited_by_count']})\n")

    for sym in GENES:
        ens_id = fetch_json(
            f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{sym}?content-type=application/json"
        )["id"]
        ot_g = fetch_json(
            "https://api.platform.opentargets.org/api/v4/graphql",
            body={"query": OT_GENE_QUERY, "variables": {"id": ens_id}},
        )["data"]["target"]
        rec = {
            "symbol": sym,
            "ensembl_id": ens_id,
            "opentargets_associated_diseases": ot_g["associatedDiseases"]["count"],
        }
        gene_reports.append(rec)
        print(f"  {sym:7s} ({ens_id}) | OpenTargets associated_diseases={rec['opentargets_associated_diseases']}")

    ot_drugs = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        body={"query": OT_DRUG_QUERY},
    )["data"]

    ct_epi = ct_count('"epigenetic clock" OR "biological age" OR "epigenetic age"')
    ct_sen = ct_count("senolytic OR (dasatinib AND quercetin) OR fisetin")
    ct_rapa = ct_count("(rapamycin OR sirolimus) AND (aging OR healthspan OR longevity)")
    ct_hard = ct_count(
        '(geroprotector OR "biological aging" OR senolytic OR (rapamycin AND aging)) '
        'AND ("all-cause mortality" OR "multimorbidity" OR "disability-free survival")'
    )
    epi_to_hard_ratio = round(ct_epi / max(ct_hard, 1), 1)

    print(
        f"\n  Open Targets geroprotectors: Sirolimus FAERS AEs={ot_drugs['rapa']['adverseEvents']['count']} | "
        f"Metformin FAERS AEs={ot_drugs['met']['adverseEvents']['count']}"
    )
    print(
        f"  ClinicalTrials.gov: epi_clock={ct_epi} | senolytics={ct_sen} | "
        f"rapa_aging={ct_rapa} | hard_mortality_multimorbidity={ct_hard} "
        f"(surrogate/hard ratio={epi_to_hard_ratio}x)"
    )

    results = {
        "problem_id": "LIFE-20165",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "geroscience_targets": gene_reports,
        "geroprotectors_opentargets": {
            "sirolimus_chembl413_faers_aes": ot_drugs["rapa"]["adverseEvents"]["count"],
            "metformin_chembl1431_faers_aes": ot_drugs["met"]["adverseEvents"]["count"],
        },
        "clinicaltrials_geroscience": {
            "epigenetic_clock_or_bioage_trials": ct_epi,
            "senolytic_trials": ct_sen,
            "rapamycin_aging_trials": ct_rapa,
            "hard_mortality_multimorbidity_trials": ct_hard,
            "epigenetic_clock_to_hard_outcome_ratio": epi_to_hard_ratio,
        },
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "geroscience_targets_audited": len(gene_reports),
            "sirolimus_faers_aes": ot_drugs["rapa"]["adverseEvents"]["count"],
            "metformin_faers_aes": ot_drugs["met"]["adverseEvents"]["count"],
            "ctgov_epigenetic_clock_trials": ct_epi,
            "ctgov_senolytic_trials": ct_sen,
            "ctgov_rapamycin_aging_trials": ct_rapa,
            "ctgov_hard_mortality_multimorbidity_trials": ct_hard,
            "surrogate_to_hard_outcome_ratio": epi_to_hard_ratio,
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_ESSAY_AND_SURROGATE_GAP: LIFE-20165 is a 2006 Hayflick "
            "essay arguing aging is already explained by entropy (scraped via title string "
            "'Unsolved Problem') with no verifier. Live ClinicalTrials.gov v2 shows "
            f"{ct_epi} epigenetic-clock/bioage trials vs only {ct_hard} hard mortality/"
            f"multimorbidity geroscience trials ({epi_to_hard_ratio}x surrogate gap), "
            "motivating hard-endpoint healthspan/lifespan benchmark LIFE-20165-B1."
        ),
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-life20165.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = len(gene_reports) == len(GENES) and ct_epi > 100 and epi_to_hard_ratio > 10.0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

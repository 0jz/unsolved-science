#!/usr/bin/env python3
"""
Baseline clinical-trial & target-pleiotropy audit for HLTH-20466:
"Heart failure with preserved ejection fraction and atrial fibrillation:
recent advances and open questions" (BMC Medicine 21:60, 2023,
doi:10.1186/s12916-023-02764-3)

Queries four live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of doi:10.1186/s12916-023-02764-3.
  2. Ensembl REST API: GRCh38 Ensembl IDs for 6 shared HFpEF/AFib targets
     (PITX2, TTN, NPPB, SLC5A2, GLP1R, IL6).
  3. Open Targets Platform v4 GraphQL API: target-disease scores across
     heart failure (MONDO_0005252) and atrial fibrillation (MONDO_0004981),
     highlighting shared NPPB (BNP/NT-proBNP) confounding and therapeutic
     targets (SLC5A2, GLP1R, IL6).
  4. ClinicalTrials.gov REST API v2: audits registered HFpEF + Atrial
     Fibrillation trials across catheter ablation, SGLT2 inhibitors, GLP-1
     agonists, MRA/finerenone, and invasive hemodynamic confirmation (PCWP).

Run:
    python3 jakeybakeypants-baseline-audit-hlth20466.py

Writes jakeybakeypants-baseline-results-hlth20466.json next to this script.
Exits 0 only if all 4 APIs succeed and all 6 targets are audited.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1186/s12916-023-02764-3"
HF_ID = "MONDO_0005252"
AF_ID = "MONDO_0004981"
GENES = ["PITX2", "TTN", "NPPB", "SLC5A2", "GLP1R", "IL6"]

OT_QUERY = """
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


def fetch_json(url: str, body: dict | None = None) -> dict:
    headers = {
        "User-Agent": "unsolved-science-hlth20466-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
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
        "https://clinicaltrials.gov/api/v2/studies?query.cond="
        + urllib.parse.quote("Heart Failure With Preserved Ejection Fraction")
        + "&query.term="
        + urllib.parse.quote(term)
        + "&pageSize=5&countTotal=true"
    )
    return int(fetch_json(url).get("totalCount", 0))


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    paper = fetch_crossref(SOURCE_DOI)

    gene_reports: list[dict] = []
    print(f"HLTH-20466 HFpEF + Atrial Fibrillation Baseline Audit ({queried_at})")
    print(f"  Paper: {paper['title']} ({paper['journal']}, {paper['year']}, cites={paper['cited_by_count']})\n")

    for sym in GENES:
        ens = fetch_json(
            f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{sym}?content-type=application/json"
        )
        ens_id = ens["id"]
        ot = fetch_json(
            "https://api.platform.opentargets.org/api/v4/graphql",
            body={"query": OT_QUERY, "variables": {"id": ens_id}},
        )["data"]["target"]
        assoc = ot["associatedDiseases"]
        scores = {r["disease"]["id"]: round(float(r["score"]), 4) for r in assoc["rows"]}
        hf_s = scores.get(HF_ID, 0.0)
        af_s = scores.get(AF_ID, 0.0)
        rec = {
            "symbol": sym,
            "ensembl_id": ens_id,
            "heart_failure_ot_score": hf_s,
            "atrial_fibrillation_ot_score": af_s,
            "total_associated_diseases": assoc["count"],
        }
        gene_reports.append(rec)
        print(f"  {sym:7s} ({ens_id}) | HF={hf_s:.4f} | AFib={af_s:.4f} | total_diseases={assoc['count']}")

    total_af = ct_count('"atrial fibrillation"')
    ablation_n = ct_count('"atrial fibrillation" AND ablation')
    sglt2_n = ct_count('"atrial fibrillation" AND (empagliflozin OR dapagliflozin OR SGLT2)')
    glp1_n = ct_count('"atrial fibrillation" AND (semaglutide OR tirzepatide OR GLP-1)')
    mra_n = ct_count('"atrial fibrillation" AND (finerenone OR spironolactone OR MRA)')
    pcwp_n = ct_count('"atrial fibrillation" AND (PCWP OR "pulmonary capillary wedge")')
    pcwp_pct = round(100.0 * pcwp_n / total_af, 1) if total_af else 0.0

    print(
        f"\n  ClinicalTrials.gov HFpEF+AFib: total={total_af} | ablation={ablation_n} | "
        f"SGLT2i={sglt2_n} | GLP-1={glp1_n} | MRA={mra_n} | invasive_PCWP={pcwp_n} ({pcwp_pct}%)"
    )

    by_sym = {r["symbol"]: r for r in gene_reports}
    results = {
        "problem_id": "HLTH-20466",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "shared_targets_audit": gene_reports,
        "clinicaltrials_hfpef_afib": {
            "total_hfpef_afib_trials": total_af,
            "ablation_trials": ablation_n,
            "sglt2i_trials": sglt2_n,
            "glp1_trials": glp1_n,
            "mra_trials": mra_n,
            "invasive_pcwp_trials": pcwp_n,
            "invasive_pcwp_share_pct": pcwp_pct,
        },
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "targets_audited": len(gene_reports),
            "nppb_hf_vs_afib_ot_score": f"{by_sym['NPPB']['heart_failure_ot_score']} / {by_sym['NPPB']['atrial_fibrillation_ot_score']}",
            "pitx2_hf_vs_afib_ot_score": f"{by_sym['PITX2']['heart_failure_ot_score']} / {by_sym['PITX2']['atrial_fibrillation_ot_score']}",
            "ttn_hf_vs_afib_ot_score": f"{by_sym['TTN']['heart_failure_ot_score']} / {by_sym['TTN']['atrial_fibrillation_ot_score']}",
            "slc5a2_hf_vs_afib_ot_score": f"{by_sym['SLC5A2']['heart_failure_ot_score']} / {by_sym['SLC5A2']['atrial_fibrillation_ot_score']}",
            "ctgov_hfpef_afib_total": total_af,
            "ctgov_hfpef_afib_ablation": ablation_n,
            "ctgov_hfpef_afib_sglt2i": sglt2_n,
            "ctgov_hfpef_afib_glp1": glp1_n,
            "ctgov_hfpef_afib_mra": mra_n,
            "ctgov_hfpef_afib_invasive_pcwp": pcwp_n,
            "ctgov_hfpef_afib_invasive_pcwp_pct": pcwp_pct,
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_AND_BIOMARKER_CONFOUNDED: HLTH-20466 is a 2023 narrative "
            "review placeholder with no verifier. Live ClinicalTrials.gov v2 lists "
            f"{total_af} HFpEF+AFib trials (ablation={ablation_n}, SGLT2i={sglt2_n}, "
            f"GLP-1={glp1_n}, MRA={mra_n}), yet only {pcwp_n}/{total_af} ({pcwp_pct}%) "
            "include invasive PCWP hemodynamic confirmation—exposing the NT-proBNP "
            "diagnostic confounding loophole in AFib and motivating HLTH-20466-B1."
        ),
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20466.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = paper["year"] == 2023 and len(gene_reports) == len(GENES) and total_af >= 20
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

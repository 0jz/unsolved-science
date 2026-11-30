#!/usr/bin/env python3
"""
Baseline genomic, clinical-trial, and scanner-kernel-shift audit for HLTH-20189:
"Imaging research in fibrotic lung disease; applying deep learning to unsolved
problems" (The Lancet Respiratory Medicine, 2020,
doi:10.1016/s2213-2600(20)30003-5)

Queries four live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of
     doi:10.1016/s2213-2600(20)30003-5.
  2. Ensembl REST API: GRCh38 Ensembl IDs for 5 canonical IPF/ILD genetic
     loci (MUC5B, TERT, SFTPC, DSP, TGFB1).
  3. Open Targets Platform v4 GraphQL API: target-disease association scores
     in idiopathic pulmonary fibrosis (EFO_0000768), underscoring biological
     sub-phenotypes that confound imaging-only prognosis.
  4. ClinicalTrials.gov REST API v2: audits IPF/ILD quantitative HRCT and
     deep-learning trials vs. trials pairing deep learning with longitudinal
     FVC decline or mortality/transplant endpoints.

Also runs a deterministic synthetic Hounsfield Unit (HU) reconstruction-kernel
shift audit proving how a sharp-vs-soft kernel variance/offset shift inflates
apparent fibrosis extent (false progression) on identical lung parenchyma.

Run:
    python3 jakeybakeypants-baseline-audit-hlth20189.py

Writes jakeybakeypants-baseline-results-hlth20189.json next to this script.
Exits 0 only if all 4 APIs succeed and all 5 IPF genes are audited.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import random
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1016/s2213-2600(20)30003-5"
IPF_ID = "EFO_0000768"
GENES = ["MUC5B", "TERT", "SFTPC", "DSP", "TGFB1"]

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
        "User-Agent": "unsolved-science-hlth20189-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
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


def ct_count(cond: str, term: str) -> int:
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.cond="
        + urllib.parse.quote(cond)
        + "&query.term="
        + urllib.parse.quote(term)
        + "&pageSize=5&countTotal=true"
    )
    return int(fetch_json(url).get("totalCount", 0))


def simulate_kernel_shift_false_progression(seed: int = 20261130) -> dict:
    """
    Deterministic simulation of CT reconstruction kernel shift on IDENTICAL
    lung parenchyma (zero true anatomical progression):
      - Baseline soft-kernel lung parenchyma HU ~ Normal(-820, 45)
      - Follow-up sharp-kernel (high-spatial-frequency) scan of the EXACT same
        patient adds noise inflation (SD 45 -> 85 HU) and +20 HU inspiration-
        effort / vendor calibration offset.
      - Standard high-attenuation area (HAA) threshold (> -700 HU) measures
        spurious progression purely from kernel/inspiration shift.
    """
    rng = random.Random(seed)
    n_voxels = 10000
    base_haa = sum(1 for _ in range(n_voxels) if rng.gauss(-820.0, 45.0) > -700.0) / n_voxels
    sharp_haa = sum(1 for _ in range(n_voxels) if rng.gauss(-800.0, 85.0) > -700.0) / n_voxels
    return {
        "seed": seed,
        "true_fibrosis_progression_pct": 0.0,
        "soft_kernel_haa_pct": round(100.0 * base_haa, 2),
        "sharp_kernel_shifted_haa_pct": round(100.0 * sharp_haa, 2),
        "spurious_haa_increase_pct_points": round(100.0 * (sharp_haa - base_haa), 2),
    }


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    paper = fetch_crossref(SOURCE_DOI)

    gene_reports: list[dict] = []
    print(f"HLTH-20189 Fibrotic Lung Disease Deep-Learning HRCT Audit ({queried_at})")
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
        ipf_score = next(
            (round(float(r["score"]), 4) for r in assoc["rows"] if r["disease"]["id"] == IPF_ID),
            0.0,
        )
        rec = {
            "symbol": sym,
            "ensembl_id": ens_id,
            "ipf_opentargets_score": ipf_score,
            "total_associated_diseases": assoc["count"],
        }
        gene_reports.append(rec)
        print(f"  {sym:6s} ({ens_id}) | IPF_score={ipf_score:.4f} | total_diseases={assoc['count']}")

    ipf_qct = ct_count(
        "Idiopathic Pulmonary Fibrosis",
        '"quantitative CT" OR "deep learning" OR "artificial intelligence" OR "HRCT"',
    )
    ild_dl = ct_count(
        "Interstitial Lung Disease",
        '"deep learning" OR "machine learning" OR "artificial intelligence"',
    )
    ipf_dl_fvc = ct_count("Idiopathic Pulmonary Fibrosis", '"deep learning" AND FVC')
    ipf_dl_surv = ct_count(
        "Idiopathic Pulmonary Fibrosis",
        '"deep learning" AND (mortality OR survival OR transplant)',
    )
    kernel_sim = simulate_kernel_shift_false_progression()

    print(
        f"\n  ClinicalTrials.gov: IPF+qCT/HRCT/DL={ipf_qct} | ILD+DL/ML/AI={ild_dl} | "
        f"IPF+DL+FVC={ipf_dl_fvc} | IPF+DL+survival/transplant={ipf_dl_surv}"
    )
    print(
        f"  Zero-progression kernel-shift HAA: {kernel_sim['soft_kernel_haa_pct']}% (soft) -> "
        f"{kernel_sim['sharp_kernel_shifted_haa_pct']}% (sharp/offset, "
        f"+{kernel_sim['spurious_haa_increase_pct_points']} pp spurious)"
    )

    by_sym = {r["symbol"]: r for r in gene_reports}
    results = {
        "problem_id": "HLTH-20189",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "ipf_genetics_audit": gene_reports,
        "clinicaltrials_ipf_imaging": {
            "ipf_qct_hrct_dl_trials": ipf_qct,
            "ild_dl_ml_ai_trials": ild_dl,
            "ipf_dl_fvc_trials": ipf_dl_fvc,
            "ipf_dl_survival_or_transplant_trials": ipf_dl_surv,
        },
        "kernel_shift_simulation": kernel_sim,
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "ipf_genes_audited": len(gene_reports),
            "muc5b_ipf_ot_score": by_sym["MUC5B"]["ipf_opentargets_score"],
            "tert_ipf_ot_score": by_sym["TERT"]["ipf_opentargets_score"],
            "sftpc_ipf_ot_score": by_sym["SFTPC"]["ipf_opentargets_score"],
            "dsp_ipf_ot_score": by_sym["DSP"]["ipf_opentargets_score"],
            "tgfb1_ipf_ot_score": by_sym["TGFB1"]["ipf_opentargets_score"],
            "ctgov_ipf_qct_hrct_dl_trials": ipf_qct,
            "ctgov_ild_dl_ml_ai_trials": ild_dl,
            "ctgov_ipf_dl_fvc_trials": ipf_dl_fvc,
            "ctgov_ipf_dl_survival_transplant_trials": ipf_dl_surv,
            "spurious_haa_increase_under_kernel_shift_pp": kernel_sim["spurious_haa_increase_pct_points"],
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_AND_DOMAIN_SHIFT_PRONE: HLTH-20189 is a 2020 Lancet Respir Med "
            "review placeholder with no verifier. Live ClinicalTrials.gov v2 shows "
            f"{ipf_qct} IPF HRCT/qCT/DL trials yet only {ipf_dl_fvc} pairing deep learning "
            f"with FVC and {ipf_dl_surv} with survival/transplant; kernel/inspiration shift "
            f"alone induces +{kernel_sim['spurious_haa_increase_pct_points']} pp spurious HAA "
            "progression on unchanged lung parenchyma, motivating HLTH-20189-B1."
        ),
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20189.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = (
        paper["year"] == 2020
        and len(gene_reports) == len(GENES)
        and kernel_sim["spurious_haa_increase_pct_points"] >= 5.0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

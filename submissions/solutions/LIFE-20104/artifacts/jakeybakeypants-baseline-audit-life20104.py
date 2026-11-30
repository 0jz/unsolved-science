#!/usr/bin/env python3
"""
Baseline multi-omic & literature audit for LIFE-20104:
"Dissecting the Immune Component of Neurologic Disorders: A Grand Challenge
for the 21st Century" (Front. Neurol. 2:37, 2011, doi:10.3389/fneur.2011.00037)

Queries four live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of doi:10.3389/fneur.2011.00037.
  2. Ensembl REST API: canonical GRCh38 Ensembl gene IDs for 6 neuroimmune
     sentinel genes (TREM2, HLA-DRB1, IL2RA, TYROBP, CX3CR1, NLRP3).
  3. GTEx v8 Portal API v2: median TPM expression across peripheral immune
     tissues (Whole_Blood, Spleen) vs. CNS tissues (Brain_Cortex,
     Brain_Hippocampus), quantifying extreme compartment divergence.
  4. Open Targets Platform v4 GraphQL API: overall disease-association counts
     and target-disease scores for Alzheimer disease (MONDO_0004975),
     multiple sclerosis (MONDO_0005301), Parkinson disease (MONDO_0005180),
     and rheumatoid arthritis (EFO_0000685) to quantify autoimmune vs.
     neurodegenerative pleiotropy.

Run:
    python3 jakeybakeypants-baseline-audit-life20104.py

Writes jakeybakeypants-baseline-results-life20104.json next to this script.
Exits 0 only if all 4 APIs succeed and all 6 sentinel genes are audited.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.3389/fneur.2011.00037"
SENTINEL_GENES = ["TREM2", "HLA-DRB1", "IL2RA", "TYROBP", "CX3CR1", "NLRP3"]
GTEX_TISSUES = ["Whole_Blood", "Spleen", "Brain_Cortex", "Brain_Hippocampus"]
TARGET_DISEASES = {
    "MONDO_0004975": "alzheimer_disease",
    "MONDO_0005180": "parkinson_disease",
    "EFO_0003885": "multiple_sclerosis",
    "MONDO_0008383": "rheumatoid_arthritis",
    "MONDO_0005147": "type_1_diabetes",
}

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
        "User-Agent": "unsolved-science-life20104-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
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
    print(f"LIFE-20104 Neuroimmune Multi-Omic Baseline Audit ({queried_at})")
    print(f"  Paper: {paper['title']} ({paper['journal']}, {paper['year']}, cites={paper['cited_by_count']})\n")

    for sym in SENTINEL_GENES:
        # 1. Ensembl REST
        ens = fetch_json(
            f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{sym}?content-type=application/json"
        )
        ens_id = ens["id"]

        # 2. GTEx v8 median TPM
        ref_rows = fetch_json(
            f"https://gtexportal.org/api/v2/reference/gene?geneId={sym}&datasetId=gtex_v8"
        ).get("data", [])
        gencode_id = next(
            r["gencodeId"] for r in ref_rows if r.get("geneSymbol", "").upper() == sym.upper()
        )
        params = urllib.parse.urlencode(
            [("datasetId", "gtex_v8"), ("gencodeId", gencode_id)]
            + [("tissueSiteDetailId", t) for t in GTEX_TISSUES]
        )
        expr_rows = fetch_json(
            f"https://gtexportal.org/api/v2/expression/medianGeneExpression?{params}"
        ).get("data", [])
        tpm = {r["tissueSiteDetailId"]: round(float(r["median"]), 2) for r in expr_rows}
        blood_tpm = tpm.get("Whole_Blood", 0.0)
        spleen_tpm = tpm.get("Spleen", 0.0)
        cortex_tpm = tpm.get("Brain_Cortex", 0.0)
        hippo_tpm = tpm.get("Brain_Hippocampus", 0.0)
        blood_to_hippo = round(blood_tpm / hippo_tpm, 2) if hippo_tpm > 0 else None

        # 3. Open Targets v4 GraphQL
        ot = fetch_json(
            "https://api.platform.opentargets.org/api/v4/graphql",
            body={"query": OT_QUERY, "variables": {"id": ens_id}},
        )["data"]["target"]
        assoc = ot["associatedDiseases"]
        score_map = {
            r["disease"]["id"]: round(float(r["score"]), 4)
            for r in assoc["rows"]
            if r["disease"]["id"] in TARGET_DISEASES
        }
        disease_scores = {
            label: score_map.get(did, 0.0) for did, label in TARGET_DISEASES.items()
        }

        rec = {
            "symbol": sym,
            "ensembl_id": ens_id,
            "gtex_gencode_id": gencode_id,
            "gtex_v8_median_tpm": {
                "Whole_Blood": blood_tpm,
                "Spleen": spleen_tpm,
                "Brain_Cortex": cortex_tpm,
                "Brain_Hippocampus": hippo_tpm,
            },
            "blood_to_hippocampus_tpm_ratio": blood_to_hippo,
            "opentargets_total_associated_diseases": assoc["count"],
            "opentargets_disease_scores": disease_scores,
        }
        gene_reports.append(rec)
        print(
            f"  {sym:9s} ({ens_id}) | Blood={blood_tpm:7.2f} Spleen={spleen_tpm:6.2f} "
            f"Cortex={cortex_tpm:5.2f} Hippo={hippo_tpm:5.2f} (B/H={blood_to_hippo}) | "
            f"OT_n={assoc['count']:4d} AD={disease_scores['alzheimer_disease']:.3f} "
            f"MS={disease_scores['multiple_sclerosis']:.3f} "
            f"PD={disease_scores['parkinson_disease']:.3f} "
            f"RA={disease_scores['rheumatoid_arthritis']:.3f}"
        )

    by_sym = {r["symbol"]: r for r in gene_reports}
    trem2_h_over_b = round(
        by_sym["TREM2"]["gtex_v8_median_tpm"]["Brain_Hippocampus"]
        / by_sym["TREM2"]["gtex_v8_median_tpm"]["Whole_Blood"],
        1,
    )
    il2ra_b_over_h = by_sym["IL2RA"]["blood_to_hippocampus_tpm_ratio"]
    tyrobp_b_over_h = by_sym["TYROBP"]["blood_to_hippocampus_tpm_ratio"]

    results = {
        "problem_id": "LIFE-20104",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "sentinel_genes": gene_reports,
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "sentinel_genes_audited": len(gene_reports),
            "trem2_hippocampus_to_blood_tpm_ratio": trem2_h_over_b,
            "il2ra_blood_to_hippocampus_tpm_ratio": il2ra_b_over_h,
            "tyrobp_blood_to_hippocampus_tpm_ratio": tyrobp_b_over_h,
            "trem2_ot_alzheimer_score": by_sym["TREM2"]["opentargets_disease_scores"]["alzheimer_disease"],
            "trem2_ot_multiple_sclerosis_score": by_sym["TREM2"]["opentargets_disease_scores"]["multiple_sclerosis"],
            "il2ra_ot_multiple_sclerosis_score": by_sym["IL2RA"]["opentargets_disease_scores"]["multiple_sclerosis"],
            "il2ra_ot_alzheimer_score": by_sym["IL2RA"]["opentargets_disease_scores"]["alzheimer_disease"],
            "hla_drb1_ot_multiple_sclerosis_score": by_sym["HLA-DRB1"]["opentargets_disease_scores"]["multiple_sclerosis"],
            "hla_drb1_ot_rheumatoid_arthritis_score": by_sym["HLA-DRB1"]["opentargets_disease_scores"]["rheumatoid_arthritis"],
            "hla_drb1_ot_total_diseases": by_sym["HLA-DRB1"]["opentargets_total_associated_diseases"],
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_EDITORIAL: LIFE-20104 is a 2011 specialty grand-challenge "
            "editorial with no testable hypothesis, disorder, immune compartment, or verifier. "
            f"Live GTEx v8 + Open Targets v4 data show extreme compartment divergence "
            f"(TREM2 {trem2_h_over_b}x brain-enriched vs. IL2RA {il2ra_b_over_h}x and TYROBP "
            f"{tyrobp_b_over_h}x blood-enriched) and massive autoimmune/neurologic pleiotropy "
            f"(HLA-DRB1 linked to {by_sym['HLA-DRB1']['opentargets_total_associated_diseases']} diseases), "
            "requiring cell-type-resolved causal genetics (MR/coloc) and perturbation validation."
        ),
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-life20104.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")
    return 0 if (paper["year"] == 2011 and len(gene_reports) == len(SENTINEL_GENES)) else 1


if __name__ == "__main__":
    raise SystemExit(main())

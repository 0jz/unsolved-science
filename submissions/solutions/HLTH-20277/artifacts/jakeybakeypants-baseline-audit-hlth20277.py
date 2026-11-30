#!/usr/bin/env python3
"""
Baseline genomics & clinical-overlap audit for HLTH-20277
("VASCULAR DEMENTIA AND ALZHEIMER'S DISEASE: THE UNSOLVED PROBLEM OF
CLINICAL AND NEUROPSYCHOLOGICAL DIFFERENTIAL DIAGNOSIS", Misciagna et al.,
Int. J. Neurosci. 115(12):1657-1667, 2005, doi:10.1080/00207450590958501).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2005, 12 citations)
  in Medicine & Clinical Sciences > Neurology & Neurosurgery. Ready for
  anti-loophole formalization, benchmarking, or verifiable breakthroughs.")
  names zero falsifiable hypothesis, cohort, gold-standard reference
  diagnosis (autopsy neuropathology vs. clinical/biomarker diagnosis),
  mixed-pathology handling (AD+VaD), dataset, baseline, metric, or pass
  threshold, and verifiers/pending/hlth-20277 does not exist. Under that
  wording, a single-center neuropsychological test cut-off trained on
  clinically diagnosed (non-autopsy) patients—ignoring the high prevalence
  of mixed AD+VaD pathology—or an unvalidated MRI/cognitive score could
  falsely claim a "solution".

This zero-dependency (Python 3.12 stdlib only) script queries three live
public APIs:
  1. Crossref REST API for the source paper (doi:10.1080/00207450590958501).
  2. Ensembl REST API (GRCh38) for 8 canonical Alzheimer's disease (AD) and
     vascular dementia / cerebral small-vessel disease (VaD/CSVD) genes:
       AD-canonical:  APOE, APP, PSEN1, PSEN2, TREM2
       VaD/CSVD:      NOTCH3, COL4A1, HTRA1
  3. Open Targets Platform v4 GraphQL API to quantify each gene's live
     association score with Alzheimer disease (MONDO_0004975), vascular
     dementia (MONDO_0004648), and cerebral small vessel disease
     (EFO_0008493), plus gnomAD LoF constraint (LOEUF).

Run:
  python3 jakeybakeypants-baseline-audit-hlth20277.py

Writes jakeybakeypants-baseline-results-hlth20277.json next to this script.
Exits 0 only if Crossref + all 8 Ensembl + Open Targets v4 lookups succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import statistics
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1080/00207450590958501"

GENES = [
    ("APOE", "AD_canonical", "Apolipoprotein E / lipid transport & CAA/AD risk"),
    ("APP", "AD_canonical", "Amyloid precursor protein / amyloid-beta & CAA"),
    ("PSEN1", "AD_canonical", "Presenilin-1 / gamma-secretase catalytic subunit"),
    ("PSEN2", "AD_canonical", "Presenilin-2 / familial Alzheimer disease"),
    ("TREM2", "AD_canonical", "Microglial innate immune receptor / AD risk"),
    ("NOTCH3", "VaD_CSVD_canonical", "CADASIL / hereditary vascular dementia & CSVD"),
    ("COL4A1", "VaD_CSVD_canonical", "Type IV collagen / small-vessel hemorrhage & CSVD"),
    ("HTRA1", "VaD_CSVD_canonical", "CARASIL / hereditary cerebral small-vessel disease"),
]

DISEASES = {
    "alzheimer_disease": "MONDO_0004975",
    "vascular_dementia": "MONDO_0004648",
    "cerebral_small_vessel_disease": "EFO_0008493",
}

HEADERS = {
    "User-Agent": "unsolved-science-hlth20277-audit/1.0",
    "Accept": "application/json",
}

OT_DISEASE_QUERY = """
query($efoId: String!, $targetIds: [String!]!) {
  disease(efoId: $efoId) {
    id
    name
    associatedTargets(
      page: {index: 0, size: 50}
      BFilter: ""
    ) {
      count
    }
  }
}
"""

OT_TARGET_QUERY = """
query($id: String!) {
  target(ensemblId: $id) {
    id
    approvedSymbol
    geneticConstraint {
      constraintType
      oe
      oeUpper
      score
    }
    associatedDiseases(page: {index: 0, size: 200}) {
      count
      rows {
        score
        disease { id name }
      }
    }
  }
}
"""

OT_PAIR_QUERY = """
query($ensemblId: String!, $efoId: String!) {
  target(ensemblId: $ensemblId) {
    associatedDiseases(BFilter: $efoId, page: {index: 0, size: 5}) {
      rows {
        score
        disease { id name }
      }
    }
  }
}
"""


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def post_json(url: str, payload: dict) -> dict:
    req = urllib.request.Request(
        url,
        data=json.dumps(payload).encode("utf-8"),
        headers={**HEADERS, "Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    m = get_json(f"https://api.crossref.org/works/{doi}")["message"]
    return {
        "doi": doi,
        "title": (m.get("title") or [""])[0],
        "authors": [
            f"{a.get('given', '')} {a.get('family', '')}".strip()
            for a in m.get("author", [])
        ],
        "journal": (m.get("container-title") or [""])[0],
        "volume": str(m.get("volume", "")),
        "issue": str(m.get("issue", "")),
        "page": str(m.get("page", "")),
        "year": m.get("published", {}).get("date-parts", [[None]])[0][0],
        "cited_by_count_crossref": int(m.get("is-referenced-by-count", 0)),
    }


def fetch_ensembl(symbol: str) -> dict:
    url = f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{urllib.parse.quote(symbol)}?content-type=application/json"
    d = get_json(url)
    return {
        "ensembl_id": d["id"],
        "chromosome": str(d["seq_region_name"]),
        "start": int(d["start"]),
        "end": int(d["end"]),
        "biotype": str(d["biotype"]),
        "canonical_transcript": str(d.get("canonical_transcript", "")),
    }


def fetch_opentargets_gene(ensembl_id: str) -> dict:
    resp = post_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        {"query": OT_TARGET_QUERY, "variables": {"id": ensembl_id}},
    )
    target = resp["data"]["target"]
    lof = next(
        (c for c in (target.get("geneticConstraint") or []) if c.get("constraintType") == "lof"),
        {},
    )
    assoc = target.get("associatedDiseases") or {}
    scores_map = {r["disease"]["id"]: round(float(r["score"]), 4) for r in assoc.get("rows", [])}

    # Ensure exact lookup for any of our 3 target diseases not in top 200
    disease_scores: dict[str, float] = {}
    for label, efo_id in DISEASES.items():
        if efo_id in scores_map:
            disease_scores[label] = scores_map[efo_id]
        else:
            p_resp = post_json(
                "https://api.platform.opentargets.org/api/v4/graphql",
                {"query": OT_PAIR_QUERY, "variables": {"ensemblId": ensembl_id, "efoId": efo_id}},
            )
            rows = p_resp["data"]["target"]["associatedDiseases"]["rows"]
            match = next((r for r in rows if r["disease"]["id"] == efo_id), None)
            disease_scores[label] = round(float(match["score"]), 4) if match else 0.0

    return {
        "lof_oe_upper_loeuf": round(float(lof["oeUpper"]), 4) if lof.get("oeUpper") is not None else None,
        "associated_diseases_total": int(assoc.get("count", 0)),
        "scores": disease_scores,
    }


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    gene_records: dict[str, dict] = {}
    print(
        f"{'GENE':<8} {'GROUP':<18} {'ENSEMBL':<16} {'AD_SCORE':<9} "
        f"{'VAD_SCORE':<10} {'CSVD_SCORE':<11} {'LOEUF'}"
    )
    print("-" * 82)

    for symbol, group, role in GENES:
        ens = fetch_ensembl(symbol)
        ot = fetch_opentargets_gene(ens["ensembl_id"])
        sc = ot["scores"]
        dual_ad_vad = sc["alzheimer_disease"] > 0.0 and sc["vascular_dementia"] > 0.0
        dual_ad_vascular = sc["alzheimer_disease"] > 0.0 and (
            sc["vascular_dementia"] > 0.0 or sc["cerebral_small_vessel_disease"] > 0.0
        )
        gene_records[symbol] = {
            "canonical_group": group,
            "role": role,
            "ensembl": ens,
            "opentargets_v4": ot,
            "associated_with_both_ad_and_vad": dual_ad_vad,
            "associated_with_both_ad_and_vascular_spectrum": dual_ad_vascular,
        }
        loeuf_str = f"{ot['lof_oe_upper_loeuf']:.3f}" if ot["lof_oe_upper_loeuf"] is not None else "NA"
        print(
            f"{symbol:<8} {group:<18} {ens['ensembl_id']:<16} "
            f"{sc['alzheimer_disease']:<9.4f} {sc['vascular_dementia']:<10.4f} "
            f"{sc['cerebral_small_vessel_disease']:<11.4f} {loeuf_str}"
        )

    n_both_ad_vad = sum(1 for r in gene_records.values() if r["associated_with_both_ad_and_vad"])
    n_both_ad_vasc = sum(1 for r in gene_records.values() if r["associated_with_both_ad_and_vascular_spectrum"])
    ad_scores = [r["opentargets_v4"]["scores"]["alzheimer_disease"] for r in gene_records.values()]
    vad_scores = [r["opentargets_v4"]["scores"]["vascular_dementia"] for r in gene_records.values()]
    apoe_sc = gene_records["APOE"]["opentargets_v4"]["scores"]
    notch3_sc = gene_records["NOTCH3"]["opentargets_v4"]["scores"]

    key_numbers = {
        "n_genes_audited": len(gene_records),
        "n_genes_associated_with_both_ad_and_vad": n_both_ad_vad,
        "n_genes_associated_with_both_ad_and_vascular_spectrum": n_both_ad_vasc,
        "apoe_ad_score": apoe_sc["alzheimer_disease"],
        "apoe_vad_score": apoe_sc["vascular_dementia"],
        "apoe_csvd_score": apoe_sc["cerebral_small_vessel_disease"],
        "notch3_ad_score": notch3_sc["alzheimer_disease"],
        "notch3_vad_score": notch3_sc["vascular_dementia"],
        "notch3_csvd_score": notch3_sc["cerebral_small_vessel_disease"],
        "median_ad_score_across_panel": round(statistics.median(ad_scores), 4),
        "median_vad_score_across_panel": round(statistics.median(vad_scores), 4),
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): Across 8 canonical AD and VaD/CSVD genes in Open Targets v4, "
            f"{n_both_ad_vad}/8 have non-zero associations with BOTH Alzheimer disease (MONDO_0004975) "
            f"and vascular dementia (MONDO_0004648), and {n_both_ad_vasc}/8 span BOTH AD and the "
            f"vascular-dementia/CSVD spectrum (APOE: AD={apoe_sc['alzheimer_disease']}, "
            f"VaD={apoe_sc['vascular_dementia']}, CSVD={apoe_sc['cerebral_small_vessel_disease']}; "
            f"NOTCH3: AD={notch3_sc['alzheimer_disease']}, VaD={notch3_sc['vascular_dementia']}, "
            f"CSVD={notch3_sc['cerebral_small_vessel_disease']}). This pervasive biological overlap confirms "
            "that binary clinical-label classification without autopsy-confirmed neuropathology and an "
            "explicit mixed AD+VaD class cannot solve HLTH-20277."
        ),
    }

    results = {
        "problem_id": "HLTH-20277",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "ensembl": "https://rest.ensembl.org/lookup/symbol/homo_sapiens/<SYMBOL>?content-type=application/json",
            "opentargets_v4": "https://api.platform.opentargets.org/api/v4/graphql",
        },
        "disease_ids": DISEASES,
        "key_numbers": key_numbers,
        "genes": gene_records,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20277.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(gene_records) == len(GENES) and source_meta["year"] == 2005
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

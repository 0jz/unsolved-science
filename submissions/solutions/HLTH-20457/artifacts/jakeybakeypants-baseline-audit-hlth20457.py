#!/usr/bin/env python3
"""
Baseline sarcopenia genomics & clinical-trial audit for HLTH-20457
("Sarcopenia - Molecular mechanisms and open questions",
Ageing Res. Rev. 65:101200, 2021 [online 2020],
doi:10.1016/j.arr.2020.101200).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2020, 584 citations)
  in Nutrition & Dietetics > Human Nutrition & Metabolism. Ready for
  anti-loophole formalization, benchmarking, or verifiable breakthroughs.")
  is a review paper mis-tiered as `tier2_simulation / docker_benchmark`
  with no implemented verifier (`verifiers/pending/hlth-20457` does not
  exist) and zero falsifiable hypothesis, diagnostic consensus standard
  (EWGSOP2 / AWGS / SDOC), functional physical-performance endpoint
  (SPPB, gait speed, 6-minute walk, falls/disability), or RCT control.
  Under this wording, a drug or supplement that increases DXA lean mass
  alone without improving physical function—the exact surrogate that led
  to myostatin/ACVR2B inhibitor Phase II/III clinical failures—or a mouse
  hindlimb-unloading experiment could falsely claim a "solution".

This zero-dependency (Python 3.12 stdlib only) script queries five live
public APIs:
  1. Crossref REST API (doi:10.1016/j.arr.2020.101200).
  2. Ensembl REST API (GRCh38) for 5 canonical sarcopenia/atrophy genes:
     MSTN (myostatin), ACVR2B, FOXO3, TRIM63 (MuRF1), FBXO32 (Atrogin-1).
  3. GTEx Portal API v2 (gtex_v8, 54 tissues): Muscle_Skeletal vs.
     Whole_Blood median TPM.
  4. Open Targets Platform v4 GraphQL: gnomAD LOEUF and disease counts.
  5. ClinicalTrials.gov v2 REST API: total interventional sarcopenia
     trials, Phase III trials, myostatin/activin pathway trials, and
     trials including functional endpoints (SPPB / gait speed / 6MWT).

Run:
  python3 jakeybakeypants-baseline-audit-hlth20457.py

Writes jakeybakeypants-baseline-results-hlth20457.json next to this script.
Exits 0 only if all 5 API sources succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1016/j.arr.2020.101200"

GENES = [
    ("MSTN", "Myostatin (GDF8) — negative regulator of skeletal muscle growth"),
    ("ACVR2B", "Activin type IIB receptor — bimagrumab/myostatin signaling target"),
    ("FOXO3", "Forkhead transcription factor driving atrogin-1/MuRF1 atrophy program"),
    ("TRIM63", "MuRF1 E3 ubiquitin ligase — sarcomeric protein degradation"),
    ("FBXO32", "Atrogin-1 (MAFbx) E3 ubiquitin ligase — muscle atrophy effector"),
]

HEADERS = {
    "User-Agent": "unsolved-science-hlth20457-audit/1.0",
    "Accept": "application/json",
}

OT_QUERY = """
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
    associatedDiseases(page: {index: 0, size: 1}) {
      count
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
            for a in m.get("author", [])[:6]
        ],
        "journal": (m.get("container-title") or [""])[0],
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
        "canonical_transcript": str(d.get("canonical_transcript", "")),
    }


def fetch_gtex_v8_by_ensembl(ensembl_id: str) -> dict:
    ref_url = (
        "https://gtexportal.org/api/v2/reference/gene?"
        + urllib.parse.urlencode(
            {"geneId": ensembl_id, "gencodeVersion": "v26", "genomeBuild": "GRCh38/hg38"}
        )
    )
    gencode_id = get_json(ref_url)["data"][0]["gencodeId"]
    expr_url = (
        "https://gtexportal.org/api/v2/expression/medianGeneExpression?"
        + urllib.parse.urlencode({"gencodeId": gencode_id, "datasetId": "gtex_v8"})
    )
    rows = get_json(expr_url).get("data", [])
    by_tissue = {r["tissueSiteDetailId"]: float(r["median"]) for r in rows}
    peak_tissue = max(by_tissue, key=by_tissue.get) if by_tissue else None
    expressed = sum(1 for v in by_tissue.values() if v >= 1.0)
    return {
        "gencode_id": gencode_id,
        "n_tissues": len(by_tissue),
        "tissues_tpm_ge_1": expressed,
        "muscle_skeletal_tpm": round(by_tissue.get("Muscle_Skeletal", 0.0), 4),
        "whole_blood_tpm": round(by_tissue.get("Whole_Blood", 0.0), 4),
        "peak_tissue": peak_tissue,
        "peak_tissue_tpm": round(by_tissue[peak_tissue], 4) if peak_tissue else None,
    }


def fetch_opentargets(ensembl_id: str) -> dict:
    resp = post_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        {"query": OT_QUERY, "variables": {"id": ensembl_id}},
    )
    target = resp["data"]["target"]
    lof = next(
        (c for c in (target.get("geneticConstraint") or []) if c.get("constraintType") == "lof"),
        {},
    )
    return {
        "lof_oe_upper_loeuf": round(float(lof["oeUpper"]), 4) if lof.get("oeUpper") is not None else None,
        "associated_diseases_count": int((target.get("associatedDiseases") or {}).get("count", 0)),
    }


def fetch_ctgov_count(term: str, adv: str = "AREA[StudyType]INTERVENTIONAL") -> int:
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(
        {"query.term": term, "filter.advanced": adv, "countTotal": "true", "pageSize": 1}
    )
    return int(get_json(url).get("totalCount", 0))


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    gene_records: dict[str, dict] = {}
    print(f"{'GENE':<8} {'ENSEMBL':<16} {'MUSCLE_TPM':<11} {'BLOOD_TPM':<10} {'DISEASES':<10} {'LOEUF'}")
    print("-" * 70)

    for symbol, role in GENES:
        ens = fetch_ensembl(symbol)
        gtex = fetch_gtex_v8_by_ensembl(ens["ensembl_id"])
        ot = fetch_opentargets(ens["ensembl_id"])
        gene_records[symbol] = {
            "role": role,
            "ensembl": ens,
            "gtex_v8": gtex,
            "opentargets_v4": ot,
        }
        loeuf_str = f"{ot['lof_oe_upper_loeuf']:.3f}" if ot["lof_oe_upper_loeuf"] is not None else "NA"
        print(
            f"{symbol:<8} {ens['ensembl_id']:<16} {gtex['muscle_skeletal_tpm']:<11.2f} "
            f"{gtex['whole_blood_tpm']:<10.2f} {ot['associated_diseases_count']:<10d} {loeuf_str}"
        )

    sarc_all = fetch_ctgov_count("sarcopenia")
    sarc_p3 = fetch_ctgov_count("sarcopenia", "AREA[StudyType]INTERVENTIONAL AND AREA[Phase]PHASE3")
    sarc_myo = fetch_ctgov_count(
        "sarcopenia AND (bimagrumab OR landogrozumab OR trevogrumab OR domagrozumab OR myostatin OR activin)"
    )
    sarc_func = fetch_ctgov_count(
        'sarcopenia AND (SPPB OR "gait speed" OR "short physical performance" OR "6-minute walk")'
    )

    p3_pct = round(100.0 * sarc_p3 / sarc_all, 2) if sarc_all > 0 else 0.0
    func_pct = round(100.0 * sarc_func / sarc_all, 2) if sarc_all > 0 else 0.0

    print("\nClinicalTrials.gov v2 Sarcopenia Audit:")
    print(f"  All interventional sarcopenia trials:       {sarc_all}")
    print(f"  Phase III sarcopenia trials:                {sarc_p3} ({p3_pct}%)")
    print(f"  Myostatin/activin pathway trials:           {sarc_myo}")
    print(f"  Trials with SPPB/gait-speed/6MWT endpoints: {sarc_func} ({func_pct}%)")

    n_muscle_gt_blood = sum(
        1
        for r in gene_records.values()
        if r["gtex_v8"]["muscle_skeletal_tpm"] > r["gtex_v8"]["whole_blood_tpm"]
    )
    trim63 = gene_records["TRIM63"]["gtex_v8"]
    fbxo32 = gene_records["FBXO32"]["gtex_v8"]
    mstn = gene_records["MSTN"]["gtex_v8"]

    key_numbers = {
        "n_sarcopenia_genes_audited": len(gene_records),
        "n_gtex_tissues_per_gene": min(r["gtex_v8"]["n_tissues"] for r in gene_records.values()),
        "n_genes_muscle_tpm_gt_whole_blood_tpm": n_muscle_gt_blood,
        "mstn_muscle_skeletal_tpm": mstn["muscle_skeletal_tpm"],
        "mstn_whole_blood_tpm": mstn["whole_blood_tpm"],
        "trim63_muscle_skeletal_tpm": trim63["muscle_skeletal_tpm"],
        "trim63_whole_blood_tpm": trim63["whole_blood_tpm"],
        "fbxo32_muscle_skeletal_tpm": fbxo32["muscle_skeletal_tpm"],
        "fbxo32_whole_blood_tpm": fbxo32["whole_blood_tpm"],
        "sarcopenia_interventional_trials_total": sarc_all,
        "sarcopenia_phase3_trials": sarc_p3,
        "sarcopenia_phase3_pct": p3_pct,
        "sarcopenia_myostatin_pathway_trials": sarc_myo,
        "sarcopenia_functional_endpoint_trials": sarc_func,
        "sarcopenia_functional_endpoint_pct": func_pct,
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): ClinicalTrials.gov v2 documents {sarc_all:,} "
            f"interventional sarcopenia trials, yet only {sarc_p3} ({p3_pct}%) reached Phase III, "
            f"only {sarc_func} ({func_pct}%) include SPPB/gait-speed/6MWT functional endpoints, and "
            f"{sarc_myo} myostatin/activin trials have yielded zero FDA-approved drugs because lean-mass "
            f"hypertrophy fails to translate to mobility gains. Meanwhile, {n_muscle_gt_blood}/5 canonical "
            f"atrophy genes are heavily skeletal-muscle-restricted vs. Whole_Blood (TRIM63={trim63['muscle_skeletal_tpm']} "
            f"vs. {trim63['whole_blood_tpm']} TPM; FBXO32={fbxo32['muscle_skeletal_tpm']} vs. "
            f"{fbxo32['whole_blood_tpm']} TPM; MSTN={mstn['muscle_skeletal_tpm']} vs. {mstn['whole_blood_tpm']} TPM). "
            "HLTH-20457 is unmeasurable as written."
        ),
    }

    results = {
        "problem_id": "HLTH-20457",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "ensembl": "https://rest.ensembl.org/lookup/symbol/homo_sapiens/<SYMBOL>?content-type=application/json",
            "gtex_v8": "https://gtexportal.org/api/v2/expression/medianGeneExpression?datasetId=gtex_v8",
            "opentargets_v4": "https://api.platform.opentargets.org/api/v4/graphql",
            "clinicaltrials_v2": "https://clinicaltrials.gov/api/v2/studies",
        },
        "key_numbers": key_numbers,
        "genes": gene_records,
        "clinical_trials_sarcopenia": {
            "all_interventional": sarc_all,
            "phase3": sarc_p3,
            "phase3_pct": p3_pct,
            "myostatin_activin_pathway": sarc_myo,
            "functional_endpoints": sarc_func,
            "functional_endpoints_pct": func_pct,
        },
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20457.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(gene_records) == len(GENES) and sarc_all > 0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

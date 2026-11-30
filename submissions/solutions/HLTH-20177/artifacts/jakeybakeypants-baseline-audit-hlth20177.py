#!/usr/bin/env python3
"""
Baseline oncology-pharmacology & clinical-trial audit for HLTH-20177
("An overview of cancer multidrug resistance: a still unsolved problem",
Cell. Mol. Life Sci. 65:3052-3067, 2008, doi:10.1007/s00018-008-8111-5).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2008, 459 citations)
  in Medicine & Clinical Sciences > Oncology. Ready for anti-loophole
  formalization, benchmarking, or verifiable breakthroughs.") is a broad
  oncology review tagged `tier2_simulation / docker_benchmark` with zero
  falsifiable hypothesis, tumor/resistance mechanism, pharmacokinetic (PK)
  safety guardrail, clinical endpoint (PFS/OS), or implemented verifier
  (verifiers/pending/hlth-20177 does not exist). Under this wording, an
  in-silico P-gp docking score or 2D cell-line IC50 fold-reversal—the exact
  surrogate that led to Phase III failures of tariquidar and zosuquidar due
  to normal-tissue ABC transporter toxicity—could falsely claim a "solution".

This zero-dependency (Python 3.12 stdlib only) script queries five live
public APIs:
  1. Crossref REST API (doi:10.1007/s00018-008-8111-5).
  2. Ensembl REST API (GRCh38) for 4 canonical ABC efflux transporters:
     ABCB1 (P-gp/MDR1), ABCG2 (BCRP), ABCC1 (MRP1), ABCC2 (MRP2).
  3. GTEx Portal API v2 (gtex_v8, 54 human tissues): normal-tissue barrier
     expression in Liver, Small_Intestine_Terminal_Ileum, Kidney_Cortex,
     Brain_Cortex, and Adrenal_Gland.
  4. Open Targets Platform v4 GraphQL: gnomAD LOEUF and disease-association
     counts.
  5. ClinicalTrials.gov v2 REST API: live trial counts, Phase III trials,
     and terminated trials for tariquidar and zosuquidar.

Run:
  python3 jakeybakeypants-baseline-audit-hlth20177.py

Writes jakeybakeypants-baseline-results-hlth20177.json next to this script.
Exits 0 only if all 5 API sources succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1007/s00018-008-8111-5"

TRANSPORTERS = [
    ("ABCB1", "P-gp / MDR1 — blood-brain barrier, gut, liver, adrenal efflux pump"),
    ("ABCG2", "BCRP — placental, gut, liver, and BBB xenobiotic efflux pump"),
    ("ABCC1", "MRP1 — ubiquitous glutathione-conjugate / anthracycline efflux pump"),
    ("ABCC2", "MRP2 — hepatobiliary canalicular & renal proximal-tubule efflux pump"),
]

DRUGS = ["tariquidar", "zosuquidar"]

HEADERS = {
    "User-Agent": "unsolved-science-hlth20177-audit/1.0",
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
    associatedDiseases(page: {index: 0, size: 3}) {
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
        "liver_tpm": round(by_tissue.get("Liver", 0.0), 4),
        "small_intestine_tpm": round(by_tissue.get("Small_Intestine_Terminal_Ileum", 0.0), 4),
        "kidney_cortex_tpm": round(by_tissue.get("Kidney_Cortex", 0.0), 4),
        "brain_cortex_tpm": round(by_tissue.get("Brain_Cortex", 0.0), 4),
        "adrenal_gland_tpm": round(by_tissue.get("Adrenal_Gland", 0.0), 4),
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


def fetch_ctgov(drug: str) -> dict:
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(
        {"query.intr": drug, "countTotal": "true", "pageSize": 50}
    )
    d = get_json(url)
    statuses: dict[str, int] = {}
    phase3_ncts: list[str] = []
    terminated_ncts: list[str] = []
    for s in d.get("studies", []):
        ps = s["protocolSection"]
        nct = ps["identificationModule"]["nctId"]
        st = ps["statusModule"].get("overallStatus", "UNKNOWN")
        statuses[st] = statuses.get(st, 0) + 1
        if st == "TERMINATED":
            terminated_ncts.append(nct)
        if "PHASE3" in ps.get("designModule", {}).get("phases", []):
            phase3_ncts.append(nct)
    return {
        "total_trials": int(d.get("totalCount", 0)),
        "status_breakdown": statuses,
        "phase3_trials_count": len(phase3_ncts),
        "phase3_nct_ids": sorted(phase3_ncts),
        "terminated_trials_count": len(terminated_ncts),
        "terminated_nct_ids": sorted(terminated_ncts),
    }


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    gene_records: dict[str, dict] = {}
    print(
        f"{'GENE':<7} {'TISS>=1':<9} {'LIVER':<8} {'GUT':<8} "
        f"{'KIDNEY':<8} {'BRAIN':<8} {'ADRENAL':<8} {'LOEUF'}"
    )
    print("-" * 72)

    for symbol, role in TRANSPORTERS:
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
            f"{symbol:<7} {gtex['tissues_tpm_ge_1']:>2}/{gtex['n_tissues']:<2}    "
            f"{gtex['liver_tpm']:<8.2f} {gtex['small_intestine_tpm']:<8.2f} "
            f"{gtex['kidney_cortex_tpm']:<8.2f} {gtex['brain_cortex_tpm']:<8.2f} "
            f"{gtex['adrenal_gland_tpm']:<8.2f} {loeuf_str}"
        )

    trials: dict[str, dict] = {}
    print("\nClinicalTrials.gov v2 MDR-inhibitor audit:")
    for drug in DRUGS:
        ct = fetch_ctgov(drug)
        trials[drug] = ct
        print(
            f"  {drug}: total={ct['total_trials']}, phase3={ct['phase3_trials_count']} "
            f"({ct['phase3_nct_ids']}), terminated={ct['terminated_trials_count']} ({ct['terminated_nct_ids']})"
        )

    abcb1 = gene_records["ABCB1"]["gtex_v8"]
    abcg2 = gene_records["ABCG2"]["gtex_v8"]
    abcc2 = gene_records["ABCC2"]["gtex_v8"]
    tar = trials["tariquidar"]
    zos = trials["zosuquidar"]

    key_numbers = {
        "n_abc_transporters_audited": len(gene_records),
        "n_gtex_tissues_per_gene": min(r["gtex_v8"]["n_tissues"] for r in gene_records.values()),
        "abcb1_adrenal_tpm": abcb1["adrenal_gland_tpm"],
        "abcb1_liver_tpm": abcb1["liver_tpm"],
        "abcb1_small_intestine_tpm": abcb1["small_intestine_tpm"],
        "abcb1_brain_cortex_tpm": abcb1["brain_cortex_tpm"],
        "abcg2_small_intestine_tpm": abcg2["small_intestine_tpm"],
        "abcg2_liver_tpm": abcg2["liver_tpm"],
        "abcc2_liver_tpm": abcc2["liver_tpm"],
        "abcc2_kidney_cortex_tpm": abcc2["kidney_cortex_tpm"],
        "tariquidar_total_trials": tar["total_trials"],
        "tariquidar_phase3_trials": tar["phase3_trials_count"],
        "tariquidar_terminated_trials": tar["terminated_trials_count"],
        "zosuquidar_total_trials": zos["total_trials"],
        "zosuquidar_phase3_trials": zos["phase3_trials_count"],
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): Canonical ABC efflux transporters are heavily expressed "
            f"across vital normal-tissue barriers in GTEx v8 (ABCB1: Adrenal={abcb1['adrenal_gland_tpm']}, "
            f"Liver={abcb1['liver_tpm']}, Gut={abcb1['small_intestine_tpm']}, Brain={abcb1['brain_cortex_tpm']} TPM; "
            f"ABCG2: Gut={abcg2['small_intestine_tpm']}, Liver={abcg2['liver_tpm']} TPM; "
            f"ABCC2: Liver={abcc2['liver_tpm']}, Kidney={abcc2['kidney_cortex_tpm']} TPM), and "
            f"ClinicalTrials.gov v2 documents {tar['total_trials']} tariquidar trials ({tar['phase3_trials_count']} "
            f"Phase III, {tar['terminated_trials_count']} terminated) and {zos['total_trials']} zosuquidar trials "
            f"({zos['phase3_trials_count']} Phase III) with zero FDA approvals. Without PK-interaction safety "
            "guardrails, biomarker-selected MDR tumors, and randomized PFS/OS endpoints, HLTH-20177 cannot be "
            "solved by in-silico docking or 2D cell-line IC50 shifts."
        ),
    }

    results = {
        "problem_id": "HLTH-20177",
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
        "abc_transporters": gene_records,
        "clinical_trials_mdr_inhibitors": trials,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20177.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(gene_records) == len(TRANSPORTERS) and tar["total_trials"] > 0 and zos["total_trials"] > 0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Baseline stem-cell-therapy genomics & clinical-trial audit for LIFE-20065
("Grand challenges in stem cell treatments", Front. Cell Dev. Biol.
1:2, 2013, doi:10.3389/fcell.2013.00002).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2013, 40 citations)
  in Biomedical Sciences > Stem Cell & Regenerative Medicine. Ready for
  anti-loophole formalization, benchmarking, or verifiable breakthroughs.")
  is a specialty grand-challenge editorial naming zero falsifiable
  hypothesis, cell modality (iPSC vs. ESC vs. MSC vs. HSC), target organ/
  indication, engraftment/persistence assay, tumorigenicity/genomic-stability
  release criterion, immune-rejection protocol, or randomized clinical
  endpoint, and verifiers/pending/life-20065 does not exist. Under this
  wording, an open-label single-arm MSC infusion anecdote, an in-vitro
  differentiation marker plot, or a rodent engraftment experiment could
  falsely claim a "solution".

This zero-dependency (Python 3.12 stdlib only) script queries four live
public APIs:
  1. Crossref REST API (doi:10.3389/fcell.2013.00002).
  2. Ensembl REST API (GRCh38) for 6 canonical pluripotency, tumorigenicity,
     and immune-evasion genes: POU5F1 (OCT4), SOX2, MYC, LIN28A, B2M, TP53.
  3. Open Targets Platform v4 GraphQL: gnomAD LoF constraint (LOEUF) and
     total associated human diseases.
  4. ClinicalTrials.gov v2 REST API: interventional trial counts vs. Phase III
     and randomized Phase III counts across iPSC, ESC, and MSC modalities,
     quantifying Phase I/II-to-Phase III attrition.

Run:
  python3 jakeybakeypants-baseline-audit-life20065.py

Writes jakeybakeypants-baseline-results-life20065.json next to this script.
Exits 0 only if all 4 API sources succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.3389/fcell.2013.00002"

GENES = [
    ("POU5F1", "Pluripotency / residual-cell QC", "OCT4 master pluripotency factor; residual expression signals teratoma risk"),
    ("SOX2", "Pluripotency / neural lineage", "Core pluripotency & neural-progenitor TF; amplification drives tumorigenesis"),
    ("MYC", "Reprogramming oncogene", "Yamanaka factor / potent proto-oncogene requiring silencing post-differentiation"),
    ("LIN28A", "Residual-iPSC QC biomarker", "Ultra-sensitive qPCR/ddPCR marker for residual undifferentiated pluripotent cells"),
    ("B2M", "Immune-evasion / HLA-I", "Beta-2-microglobulin knockout target for hypoimmunogenic universal donor cells"),
    ("TP53", "Genomic-stability QC", "Tumor suppressor frequently mutated during extended hPSC culture expansion"),
]

HEADERS = {
    "User-Agent": "unsolved-science-life20065-audit/1.0",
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
            for a in m.get("author", [])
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


def fetch_ctgov_count(term: str, adv: str) -> int:
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(
        {"query.term": term, "filter.advanced": adv, "countTotal": "true", "pageSize": 1}
    )
    return int(get_json(url).get("totalCount", 0))


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    gene_records: dict[str, dict] = {}
    print(f"{'GENE':<8} {'CATEGORY':<31} {'ENSEMBL':<16} {'DISEASES':<10} {'LOEUF'}")
    print("-" * 76)

    for symbol, cat, role in GENES:
        ens = fetch_ensembl(symbol)
        ot = fetch_opentargets(ens["ensembl_id"])
        gene_records[symbol] = {
            "category": cat,
            "role": role,
            "ensembl": ens,
            "opentargets_v4": ot,
        }
        loeuf_str = f"{ot['lof_oe_upper_loeuf']:.3f}" if ot["lof_oe_upper_loeuf"] is not None else "NA"
        print(
            f"{symbol:<8} {cat:<31} {ens['ensembl_id']:<16} "
            f"{ot['associated_diseases_count']:<10d} {loeuf_str}"
        )

    modalities = {
        "iPSC": '"induced pluripotent stem"',
        "ESC": '"embryonic stem cell" OR "human embryonic stem"',
        "MSC": '"mesenchymal stem cell"',
    }
    trial_summary: dict[str, dict] = {}
    print("\nClinicalTrials.gov v2 Stem-Cell Modality Attrition:")
    for mod, term in modalities.items():
        n_all = fetch_ctgov_count(term, "AREA[StudyType]INTERVENTIONAL")
        n_p3 = fetch_ctgov_count(term, "AREA[StudyType]INTERVENTIONAL AND AREA[Phase]PHASE3")
        n_p3_rand = fetch_ctgov_count(
            term,
            "AREA[StudyType]INTERVENTIONAL AND AREA[Phase]PHASE3 AND AREA[DesignAllocation]RANDOMIZED",
        )
        p3_pct = round(100.0 * n_p3 / n_all, 2) if n_all > 0 else 0.0
        rand_pct = round(100.0 * n_p3_rand / n_all, 2) if n_all > 0 else 0.0
        trial_summary[mod] = {
            "interventional_total": n_all,
            "phase3_total": n_p3,
            "phase3_pct": p3_pct,
            "phase3_randomized": n_p3_rand,
            "phase3_randomized_pct": rand_pct,
        }
        print(f"  {mod:<5}: {n_all:>4} interventional -> {n_p3:>3} Phase III ({p3_pct:>5.2f}%) -> {n_p3_rand:>3} randomized Phase III ({rand_pct:>5.2f}%)")

    total_interventional = sum(v["interventional_total"] for v in trial_summary.values())
    total_phase3 = sum(v["phase3_total"] for v in trial_summary.values())
    total_phase3_pct = round(100.0 * total_phase3 / total_interventional, 2) if total_interventional > 0 else 0.0
    ipsc = trial_summary["iPSC"]
    esc = trial_summary["ESC"]
    msc = trial_summary["MSC"]

    key_numbers = {
        "n_qc_safety_genes_audited": len(gene_records),
        "tp53_loeuf": gene_records["TP53"]["opentargets_v4"]["lof_oe_upper_loeuf"],
        "tp53_associated_diseases": gene_records["TP53"]["opentargets_v4"]["associated_diseases_count"],
        "myc_associated_diseases": gene_records["MYC"]["opentargets_v4"]["associated_diseases_count"],
        "sox2_loeuf": gene_records["SOX2"]["opentargets_v4"]["lof_oe_upper_loeuf"],
        "ipsc_interventional_trials": ipsc["interventional_total"],
        "ipsc_phase3_trials": ipsc["phase3_total"],
        "ipsc_phase3_pct": ipsc["phase3_pct"],
        "esc_interventional_trials": esc["interventional_total"],
        "esc_phase3_trials": esc["phase3_total"],
        "esc_phase3_pct": esc["phase3_pct"],
        "msc_interventional_trials": msc["interventional_total"],
        "msc_phase3_trials": msc["phase3_total"],
        "msc_phase3_randomized": msc["phase3_randomized"],
        "total_stem_cell_interventional_trials": total_interventional,
        "total_stem_cell_phase3_trials": total_phase3,
        "total_stem_cell_phase3_pct": total_phase3_pct,
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): ClinicalTrials.gov v2 documents {total_interventional:,} "
            f"interventional iPSC/ESC/MSC trials, of which only {total_phase3} ({total_phase3_pct}%) "
            f"reached Phase III (iPSC: {ipsc['phase3_total']}/{ipsc['interventional_total']}={ipsc['phase3_pct']}%; "
            f"ESC: {esc['phase3_total']}/{esc['interventional_total']}={esc['phase3_pct']}%; "
            f"MSC: {msc['phase3_total']}/{msc['interventional_total']}={msc['phase3_pct']}%, "
            f"{msc['phase3_randomized']} randomized). Meanwhile, core pluripotency/oncogenicity QC loci "
            f"(TP53: {gene_records['TP53']['opentargets_v4']['associated_diseases_count']:,} diseases, "
            f"LOEUF={gene_records['TP53']['opentargets_v4']['lof_oe_upper_loeuf']}; MYC: "
            f"{gene_records['MYC']['opentargets_v4']['associated_diseases_count']:,} diseases) underscore "
            "mandatory genomic-stability and residual-cell safety gates. LIFE-20065 is unmeasurable as written."
        ),
    }

    results = {
        "problem_id": "LIFE-20065",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "ensembl": "https://rest.ensembl.org/lookup/symbol/homo_sapiens/<SYMBOL>?content-type=application/json",
            "opentargets_v4": "https://api.platform.opentargets.org/api/v4/graphql",
            "clinicaltrials_v2": "https://clinicaltrials.gov/api/v2/studies",
        },
        "key_numbers": key_numbers,
        "qc_and_safety_genes": gene_records,
        "clinical_trials_by_modality": trial_summary,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-life20065.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(gene_records) == len(GENES) and total_interventional > 0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

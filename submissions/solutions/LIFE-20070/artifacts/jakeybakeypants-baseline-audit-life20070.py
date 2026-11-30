#!/usr/bin/env python3
"""
Baseline natural-product drug-discovery audit for LIFE-20070
("A Grand Challenge: Unbiased Phenotypic Function of Metabolites from
Jaspis splendens against Parkinson's Disease", J. Nat. Prod. 2016,
doi:10.1021/acs.jnatprod.5b00987).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2016, 34 citations)
  in Biomedical Sciences > Drug Discovery & Pharmaceutical Sciences. Ready
  for anti-loophole formalization, benchmarking, or verifiable breakthroughs.")
  names zero falsifiable hypothesis, dereplication/purity standard,
  cytotoxicity-vs-neuroprotection selectivity index, target-deconvolution
  confirmation, blood-brain barrier (BBB) permeability threshold (critical
  for Parkinson's disease), or in-vivo CNS efficacy endpoint, and
  verifiers/pending/life-20070 does not exist. Under this wording, a crude
  marine-sponge extract, a non-specific cytoskeletal toxin (e.g., actin-
  stabilizing jasplakinolide) producing a dramatic cell-painting morphological
  shift, or a PAINS/covalent-disulfide artifact (e.g., psammaplin A) could
  falsely claim a "solution".

This zero-dependency (Python 3.12 stdlib only) script queries four live
public APIs across 5 canonical Jaspis marine-sponge metabolites
(Jasplakinolide, Bengamide A, Bengamide B, Jaspine B, Psammaplin A):
  1. Crossref REST API (doi:10.1021/acs.jnatprod.5b00987).
  2. PubChem PUG REST API: MW, XLogP, HBD, HBA, TPSA, and CNS-BBB
     physicochemical filter pass/fail (MW <= 450 Da, TPSA <= 90 A^2, HBD <= 3).
  3. EBI ChEMBL REST API: molecule ChEMBL ID, clinical max_phase, and
     bioactivity counts.
  4. ClinicalTrials.gov v2 REST API: clinical trials in Parkinson's disease
     for Jaspis / jasplakinolide / bengamide / jaspine / psammaplin.

Run:
  python3 jakeybakeypants-baseline-audit-life20070.py

Writes jakeybakeypants-baseline-results-life20070.json next to this script.
Exits 0 only if all 4 API sources succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1021/acs.jnatprod.5b00987"

METABOLITES = [
    ("Jasplakinolide", "Cyclic depsipeptide / potent F-actin stabilizer & cytotoxin"),
    ("Bengamide A", "Marine polyketide-peptide / MetAP1/2 inhibitor"),
    ("Bengamide B", "N-methylated bengamide analog / MetAP1/2 inhibitor"),
    ("Jaspine B", "Anhydrophytosphingosine / sphingomyelin-synthase & ceramide modulator"),
    ("Psammaplin A", "Bromotyrosine disulfide / redox-reactive HDAC & DNMT inhibitor (disulfide liability)"),
]

HEADERS = {
    "User-Agent": "unsolved-science-life20070-audit/1.0",
    "Accept": "application/json",
}


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=HEADERS)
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


def fetch_pubchem(name: str) -> dict:
    url = (
        f"https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/name/{urllib.parse.quote(name)}"
        "/property/MolecularWeight,XLogP,HBondDonorCount,HBondAcceptorCount,TPSA/JSON"
    )
    p = get_json(url)["PropertyTable"]["Properties"][0]
    mw = float(p["MolecularWeight"])
    tpsa = float(p["TPSA"])
    hbd = int(p["HBondDonorCount"])
    hba = int(p["HBondAcceptorCount"])
    xlogp = float(p["XLogP"]) if p.get("XLogP") is not None else None
    cns_bbb_pass = (mw <= 450.0) and (tpsa <= 90.0) and (hbd <= 3)
    return {
        "pubchem_cid": int(p["CID"]),
        "mw_da": round(mw, 2),
        "xlogp": round(xlogp, 2) if xlogp is not None else None,
        "hbd": hbd,
        "hba": hba,
        "tpsa_a2": round(tpsa, 2),
        "passes_cns_bbb_rule": cns_bbb_pass,
    }


def fetch_chembl(name: str) -> dict:
    url = "https://www.ebi.ac.uk/chembl/api/data/molecule.json?" + urllib.parse.urlencode(
        {"pref_name__iexact": name, "limit": 1}
    )
    mols = get_json(url).get("molecules", [])
    if not mols:
        url_syn = "https://www.ebi.ac.uk/chembl/api/data/molecule.json?" + urllib.parse.urlencode(
            {"molecule_synonyms__molecule_synonym__iexact": name, "limit": 1}
        )
        mols = get_json(url_syn).get("molecules", [])
    if not mols:
        return {"chembl_id": None, "max_phase": None, "n_activities": 0}
    m = mols[0]
    cid = m["molecule_chembl_id"]
    max_phase = m.get("max_phase")
    act_url = "https://www.ebi.ac.uk/chembl/api/data/activity.json?" + urllib.parse.urlencode(
        {"molecule_chembl_id": cid, "limit": 1}
    )
    n_act = int(get_json(act_url)["page_meta"]["total_count"])
    return {
        "chembl_id": cid,
        "max_phase": float(max_phase) if max_phase is not None else None,
        "n_activities": n_act,
    }


def fetch_ctgov_pd_jaspis() -> dict:
    q_all = "jasplakinolide OR jaspamide OR bengamide OR jaspine OR psammaplin OR Jaspis"
    u1 = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(
        {"query.term": q_all, "countTotal": "true", "pageSize": 1}
    )
    u2 = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(
        {"query.term": f"({q_all}) AND Parkinson", "countTotal": "true", "pageSize": 1}
    )
    return {
        "all_indications_trials": int(get_json(u1).get("totalCount", 0)),
        "parkinsons_trials": int(get_json(u2).get("totalCount", 0)),
    }


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    records: dict[str, dict] = {}
    print(
        f"{'METABOLITE':<16} {'CID':<10} {'MW(Da)':<8} {'TPSA':<7} {'HBD':<4} "
        f"{'CNS_BBB':<8} {'CHEMBL':<14} {'PHASE':<6} {'ACTS'}"
    )
    print("-" * 84)

    for name, note in METABOLITES:
        pc = fetch_pubchem(name)
        ch = fetch_chembl(name)
        records[name] = {
            "mechanism_and_liability": note,
            "pubchem": pc,
            "chembl": ch,
        }
        phase_str = str(ch["max_phase"]) if ch["max_phase"] is not None else "0/pre"
        print(
            f"{name:<16} {pc['pubchem_cid']:<10d} {pc['mw_da']:<8.1f} "
            f"{pc['tpsa_a2']:<7.1f} {pc['hbd']:<4d} "
            f"{('PASS' if pc['passes_cns_bbb_rule'] else 'FAIL'):<8} "
            f"{(ch['chembl_id'] or 'NA'):<14} {phase_str:<6} {ch['n_activities']}"
        )

    ct = fetch_ctgov_pd_jaspis()
    print(f"\nClinicalTrials.gov v2 Jaspis metabolites: all={ct['all_indications_trials']}, Parkinson's={ct['parkinsons_trials']}")

    n_pass_bbb = sum(1 for r in records.values() if r["pubchem"]["passes_cns_bbb_rule"])
    n_clinical = sum(1 for r in records.values() if (r["chembl"]["max_phase"] or 0) > 0)
    jasp = records["Jasplakinolide"]
    psam = records["Psammaplin A"]

    key_numbers = {
        "n_jaspis_metabolites_audited": len(records),
        "n_passing_cns_bbb_rule": n_pass_bbb,
        "n_in_human_clinical_trials_chembl": n_clinical,
        "jasplakinolide_mw_da": jasp["pubchem"]["mw_da"],
        "jasplakinolide_tpsa_a2": jasp["pubchem"]["tpsa_a2"],
        "jasplakinolide_chembl_activities": jasp["chembl"]["n_activities"],
        "psammaplin_a_mw_da": psam["pubchem"]["mw_da"],
        "psammaplin_a_tpsa_a2": psam["pubchem"]["tpsa_a2"],
        "ctgov_jaspis_all_trials": ct["all_indications_trials"],
        "ctgov_jaspis_parkinsons_trials": ct["parkinsons_trials"],
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): Across 5 canonical Jaspis marine-sponge metabolites "
            f"audited via PubChem and ChEMBL, only {n_pass_bbb}/5 pass basic CNS-BBB physicochemical "
            f"filters (MW <= 450 Da, TPSA <= 90 A^2, HBD <= 3; Jasplakinolide MW={jasp['pubchem']['mw_da']} Da, "
            f"TPSA={jasp['pubchem']['tpsa_a2']} A^2, {jasp['chembl']['n_activities']} ChEMBL activities; "
            f"Psammaplin A MW={psam['pubchem']['mw_da']} Da, TPSA={psam['pubchem']['tpsa_a2']} A^2), "
            f"{n_clinical}/5 have reached human clinical trials in ChEMBL, and ClinicalTrials.gov v2 "
            f"records {ct['parkinsons_trials']} Parkinson's disease trials ({ct['all_indications_trials']} "
            "total across all indications). Without compound dereplication, cytotoxicity-vs-neuroprotection "
            "selectivity, target deconvolution, and CNS BBB penetration gates, LIFE-20070 is unmeasurable as written."
        ),
    }

    results = {
        "problem_id": "LIFE-20070",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "pubchem_pug": "https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/name/<NAME>/property/...",
            "chembl": "https://www.ebi.ac.uk/chembl/api/data/molecule.json",
            "clinicaltrials_v2": "https://clinicaltrials.gov/api/v2/studies",
        },
        "key_numbers": key_numbers,
        "jaspis_metabolites": records,
        "clinical_trials_jaspis": ct,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-life20070.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(records) == len(METABOLITES) and source_meta["year"] == 2016
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

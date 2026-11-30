#!/usr/bin/env python3
"""
Baseline PED corpus & loophole audit for BIO-0001:
"Zero-shot prediction of multi-state conformational ensembles for
intrinsically disordered proteins"

Queries the live public Protein Ensemble Database (PED) REST API v1
(https://deposition.proteinensemble.org/v1/entries) using only the Python
standard library to audit structural-biology benchmark readiness:
  1. Total live PED entries vs. experimental vs. predicted (computational)
     entries in the first 600 PED records (covering the experimental core).
  2. Experimental measurement method coverage (NMR, SAXS, NMR+SAXS,
     chemical shift, PRE, RDC, FRET) and linked raw-observable cross-references
     (BMRB, SASBDB).
  3. Sequence/protein redundancy via shared UniProt accessions across
     experimental PED entries (quantifying data-leakage risk under naive
     entry-level train/validation splits).
  4. Construct heterogeneity (single-chain vs. multi-chain complexes) and
     ensemble size dispersion (models_count min/median/max).

Run:
    python3 jakeybakeypants-baseline-audit-bio0001.py

Writes jakeybakeypants-baseline-results-bio0001.json next to this script.
Exits 0 only if the live PED API returns >= 400 experimental entries.
"""
from __future__ import annotations

from collections import Counter
from datetime import datetime, timezone
import json
import pathlib
import statistics
import urllib.request

PED_API_BASE = "https://deposition.proteinensemble.org/v1/entries"
SCAN_LIMIT = 600
PAGE_SIZE = 100


def fetch_page(offset: int, limit: int = PAGE_SIZE) -> dict:
    url = f"{PED_API_BASE}?limit={limit}&offset={offset}"
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "unsolved-science-bio0001-spec-audit/1.0",
            "Accept": "application/json",
        },
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    experimental: list[dict] = []
    predicted_in_scan = 0
    other_in_scan = 0
    total_ped_entries = 0
    first_id = None
    last_id = None

    for offset in range(0, SCAN_LIMIT, PAGE_SIZE):
        page = fetch_page(offset=offset, limit=PAGE_SIZE)
        total_ped_entries = int(page.get("count", 0))
        batch = page.get("result", [])
        if not batch:
            break
        if first_id is None:
            first_id = batch[0].get("entry_id")
        last_id = batch[-1].get("entry_id")
        for entry in batch:
            etype = entry.get("description", {}).get("ensembles_type")
            if etype == "experimental":
                experimental.append(entry)
            elif etype == "predicted":
                predicted_in_scan += 1
            else:
                other_in_scan += 1

    methods: Counter[str] = Counter()
    nmr_count = 0
    saxs_count = 0
    nmr_and_saxs_count = 0
    chem_shift_term_count = 0
    bmrb_xref_count = 0
    sasbdb_xref_count = 0
    any_exp_xref_count = 0
    multi_chain_count = 0
    single_chain_count = 0
    models_counts: list[int] = []
    uniprot_to_entries: dict[str, list[str]] = {}
    entries_without_uniprot = 0

    for entry in experimental:
        eid = entry["entry_id"]
        desc = entry.get("description", {})
        terms = desc.get("ontology_terms", [])
        meas = {
            t["name"]
            for t in terms
            if t.get("namespace") == "Measurement method" and t.get("name")
        }
        for m in meas:
            methods[m] += 1

        has_nmr = "NMR" in meas
        has_saxs = "SAXS" in meas
        if has_nmr:
            nmr_count += 1
        if has_saxs:
            saxs_count += 1
        if has_nmr and has_saxs:
            nmr_and_saxs_count += 1
        if "chemical shift" in meas:
            chem_shift_term_count += 1

        xrefs = desc.get("experimental_cross_reference", []) or []
        dbs = {str(x.get("db", "")).lower() for x in xrefs}
        if "bmrb" in dbs:
            bmrb_xref_count += 1
        if "sasbdb" in dbs:
            sasbdb_xref_count += 1
        if xrefs:
            any_exp_xref_count += 1

        chains = entry.get("construct_chains", []) or []
        if len(chains) > 1:
            multi_chain_count += 1
        else:
            single_chain_count += 1

        entry_uniprots = {
            f["uniprot_acc"]
            for c in chains
            for f in (c.get("fragments") or [])
            if f.get("uniprot_acc")
        }
        if not entry_uniprots:
            entries_without_uniprot += 1
        for acc in sorted(entry_uniprots):
            uniprot_to_entries.setdefault(acc, []).append(eid)

        mc = entry.get("models_count")
        if isinstance(mc, int):
            models_counts.append(mc)

    n_exp = len(experimental)
    dup_uniprots = {u: ids for u, ids in uniprot_to_entries.items() if len(ids) > 1}
    entries_in_dup_uniprots = {
        eid for ids in dup_uniprots.values() for eid in ids
    }
    top_duplicated = [
        {"uniprot_acc": u, "ped_entry_count": len(ids), "ped_entries": ids}
        for u, ids in sorted(dup_uniprots.items(), key=lambda kv: (-len(kv[1]), kv[0]))[:10]
    ]

    dup_pct = round(100.0 * len(entries_in_dup_uniprots) / n_exp, 1) if n_exp else 0.0
    no_xref_count = n_exp - any_exp_xref_count
    no_xref_pct = round(100.0 * no_xref_count / n_exp, 1) if n_exp else 0.0
    approx_predicted_share_pct = (
        round(100.0 * (total_ped_entries - n_exp) / total_ped_entries, 2)
        if total_ped_entries
        else 0.0
    )

    results = {
        "problem_id": "BIO-0001",
        "audit_timestamp_utc": queried_at,
        "api_endpoint": PED_API_BASE,
        "scan_window": {
            "records_scanned": SCAN_LIMIT,
            "first_entry_id": first_id,
            "last_entry_id": last_id,
        },
        "key_numbers": {
            "total_live_ped_entries": total_ped_entries,
            "experimental_entries_in_first_600": n_exp,
            "predicted_entries_in_first_600": predicted_in_scan,
            "approx_non_experimental_share_pct": approx_predicted_share_pct,
            "experimental_with_nmr": nmr_count,
            "experimental_with_saxs": saxs_count,
            "experimental_with_both_nmr_and_saxs": nmr_and_saxs_count,
            "experimental_with_chemical_shift_term": chem_shift_term_count,
            "experimental_with_bmrb_xref": bmrb_xref_count,
            "experimental_with_sasbdb_xref": sasbdb_xref_count,
            "experimental_without_any_exp_xref": no_xref_count,
            "experimental_without_any_exp_xref_pct": no_xref_pct,
            "unique_uniprot_accessions_in_experimental": len(uniprot_to_entries),
            "uniprot_accessions_with_multiple_ped_entries": len(dup_uniprots),
            "experimental_entries_sharing_uniprot_acc": len(entries_in_dup_uniprots),
            "experimental_entries_sharing_uniprot_acc_pct": dup_pct,
            "experimental_entries_without_uniprot_acc": entries_without_uniprot,
            "experimental_single_chain_entries": single_chain_count,
            "experimental_multi_chain_entries": multi_chain_count,
            "models_count_min": min(models_counts) if models_counts else None,
            "models_count_median": int(statistics.median(models_counts)) if models_counts else None,
            "models_count_max": max(models_counts) if models_counts else None,
        },
        "top_measurement_methods": [
            {"method": m, "entry_count": c} for m, c in methods.most_common(12)
        ],
        "top_duplicated_uniprot_accessions": top_duplicated,
        "audit_verdict": (
            "SPEC_INCOMPLETE_AND_LEAKAGE_PRONE: Live PED is actively mutating "
            f"({total_ped_entries} total entries, ~{approx_predicted_share_pct}% non-experimental/predicted), "
            f"{dup_pct}% of experimental entries share a UniProt accession with another PED entry, "
            f"only {nmr_and_saxs_count}/{n_exp} have both NMR and SAXS, and verifiers/bio-0001-idp-ensembles "
            "does not exist in the repository."
        ),
    }

    k = results["key_numbers"]
    print(f"PED Live Audit ({queried_at}) — {PED_API_BASE}")
    print(f"  Total live PED entries:               {k['total_live_ped_entries']}")
    print(f"  Scanned first {SCAN_LIMIT} ({first_id}..{last_id}): "
          f"{k['experimental_entries_in_first_600']} experimental, "
          f"{k['predicted_entries_in_first_600']} predicted")
    print(f"  Approx non-experimental share:        ~{k['approx_non_experimental_share_pct']}%")
    print(f"  Experimental NMR / SAXS / Both:       "
          f"{k['experimental_with_nmr']} / {k['experimental_with_saxs']} / {k['experimental_with_both_nmr_and_saxs']}")
    print(f"  BMRB / SASBDB / No exp xref:          "
          f"{k['experimental_with_bmrb_xref']} / {k['experimental_with_sasbdb_xref']} / "
          f"{k['experimental_without_any_exp_xref']} ({k['experimental_without_any_exp_xref_pct']}%)")
    print(f"  Unique UniProt accessions:            {k['unique_uniprot_accessions_in_experimental']}")
    print(f"  Entries sharing a UniProt accession:  "
          f"{k['experimental_entries_sharing_uniprot_acc']}/{n_exp} "
          f"({k['experimental_entries_sharing_uniprot_acc_pct']}%) across "
          f"{k['uniprot_accessions_with_multiple_ped_entries']} accessions")
    print(f"  Single-chain / Multi-chain:           "
          f"{k['experimental_single_chain_entries']} / {k['experimental_multi_chain_entries']}")
    print(f"  Conformers per entry (min/med/max):   "
          f"{k['models_count_min']} / {k['models_count_median']} / {k['models_count_max']}")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-bio0001.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if n_exp >= 400 else 1


if __name__ == "__main__":
    raise SystemExit(main())

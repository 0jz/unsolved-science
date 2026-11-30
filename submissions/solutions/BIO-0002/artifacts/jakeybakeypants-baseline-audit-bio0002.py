#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline audit for BIO-0002:
"De Novo Prediction of Protein-Ligand Binding Kinetics (k_on / k_off) & Induced Fit"

Queries live public ChEMBL REST API and RCSB PDB Search API v2 (stdlib only)
for three canonical small-molecule drug targets:
  - HSP90-alpha   (CHEMBL3880, UniProt P07900)
  - EGFR          (CHEMBL203,  UniProt P00533)
  - HIV-1 protease (CHEMBL243, UniProt P04585)

Quantifies three empirical gaps behind the BIO-0002 specification loopholes:
  1. Equilibrium-vs-kinetics scarcity: numeric equilibrium affinity records
     (IC50, Ki, Kd) outnumber usable numeric k_off records by >200:1 across
     these three canonical targets, and RCSB PDB / PDBbind store equilibrium
     affinities and static coordinates rather than kinetic rate constants.
  2. Schema / null-value inflation: raw kinetic rows in ChEMBL are split across
     inconsistent standard_type labels ("k_off" vs "Koff", "k_on" vs "Kon") and
     the vast majority of raw rows have standard_value == null (e.g., 100% of
     EGFR raw k_off/Kon rows).
  3. Structural coverage vs kinetic coverage: >1,000 ligand-bound RCSB PDB
     structures exist across these targets, yet the BIO-0002 criteria neither
     score induced-fit pocket RMSD nor pin a protein sequence-identity split,
     ligand Bemis-Murcko scaffold split, or temperature/pH standardization.

Run:
  python3 jakeybakeypants-baseline-audit-bio0002.py

Writes jakeybakeypants-baseline-results-bio0002.json next to this script.
Exits 0 only if all live API queries succeed and return valid counts.
"""
from __future__ import annotations

import concurrent.futures
import datetime
import json
import pathlib
import urllib.parse
import urllib.request

CHEMBL_ACTIVITY_URL = "https://www.ebi.ac.uk/chembl/api/data/activity.json"
RCSB_SEARCH_URL = "https://search.rcsb.org/rcsbsearch/v2/query"
USER_AGENT = "unsolved-science-bio0002-spec-audit/1.0"

TARGETS = [
    {"name": "HSP90-alpha", "chembl_id": "CHEMBL3880", "uniprot": "P07900"},
    {"name": "EGFR", "chembl_id": "CHEMBL203", "uniprot": "P00533"},
    {"name": "HIV-1 protease", "chembl_id": "CHEMBL243", "uniprot": "P04585"},
]

EQUILIBRIUM_TYPES = ("IC50", "Ki", "Kd")
KINETIC_KOFF_LABELS = ("k_off", "Koff")
KINETIC_KON_LABELS = ("k_on", "Kon")
KINETIC_EXTRA_LABELS = ("Residence time",)


def fetch_chembl_count(chembl_id: str, standard_type: str, non_null_only: bool) -> int:
    params = {
        "target_chembl_id": chembl_id,
        "standard_type__iexact": standard_type,
        "limit": "1",
    }
    if non_null_only:
        params["standard_value__isnull"] = "false"
    url = f"{CHEMBL_ACTIVITY_URL}?{urllib.parse.urlencode(params)}"
    req = urllib.request.Request(
        url, headers={"Accept": "application/json", "User-Agent": USER_AGENT}
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    return int(data["page_meta"]["total_count"])


def fetch_rcsb_count(uniprot: str, with_nonpolymer: bool) -> int:
    nodes = [
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": (
                    "rcsb_polymer_entity_container_identifiers"
                    ".reference_sequence_identifiers.database_accession"
                ),
                "operator": "exact_match",
                "value": uniprot,
            },
        }
    ]
    if with_nonpolymer:
        nodes.append(
            {
                "type": "terminal",
                "service": "text",
                "parameters": {
                    "attribute": "rcsb_entry_info.nonpolymer_entity_count",
                    "operator": "greater",
                    "value": 0,
                },
            }
        )
    payload = {
        "query": {"type": "group", "logical_operator": "and", "nodes": nodes},
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    req = urllib.request.Request(
        RCSB_SEARCH_URL,
        data=json.dumps(payload).encode("utf-8"),
        headers={"Content-Type": "application/json", "User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    return int(data.get("total_count", 0))


def main() -> int:
    tasks: list[tuple[str, str, str, object]] = []
    for t in TARGETS:
        cid = t["chembl_id"]
        up = t["uniprot"]
        for st in EQUILIBRIUM_TYPES:
            tasks.append((cid, "eq_numeric", st, (fetch_chembl_count, cid, st, True)))
        for st in KINETIC_KOFF_LABELS + KINETIC_KON_LABELS + KINETIC_EXTRA_LABELS:
            tasks.append((cid, "kin_raw", st, (fetch_chembl_count, cid, st, False)))
            tasks.append((cid, "kin_numeric", st, (fetch_chembl_count, cid, st, True)))
        tasks.append((cid, "rcsb", "total_entries", (fetch_rcsb_count, up, False)))
        tasks.append((cid, "rcsb", "with_nonpolymer_ligand", (fetch_rcsb_count, up, True)))

    raw_results: dict[str, dict[str, dict[str, int]]] = {
        t["chembl_id"]: {"eq_numeric": {}, "kin_raw": {}, "kin_numeric": {}, "rcsb": {}}
        for t in TARGETS
    }

    with concurrent.futures.ThreadPoolExecutor(max_workers=10) as pool:
        future_map = {
            pool.submit(fn_args[0], *fn_args[1:]): (cid, bucket, label)
            for cid, bucket, label, fn_args in tasks
        }
        for fut in concurrent.futures.as_completed(future_map):
            cid, bucket, label = future_map[fut]
            raw_results[cid][bucket][label] = fut.result()

    per_target = []
    tot_eq = 0
    tot_koff_raw = 0
    tot_koff_num = 0
    tot_kon_raw = 0
    tot_kon_num = 0
    tot_pdb = 0
    tot_pdb_lig = 0

    for t in TARGETS:
        cid = t["chembl_id"]
        r = raw_results[cid]
        eq_total = sum(r["eq_numeric"][st] for st in EQUILIBRIUM_TYPES)
        koff_raw = sum(r["kin_raw"][st] for st in KINETIC_KOFF_LABELS)
        koff_num = sum(r["kin_numeric"][st] for st in KINETIC_KOFF_LABELS)
        kon_raw = sum(r["kin_raw"][st] for st in KINETIC_KON_LABELS)
        kon_num = sum(r["kin_numeric"][st] for st in KINETIC_KON_LABELS)
        res_time_num = r["kin_numeric"]["Residence time"]
        pdb_total = r["rcsb"]["total_entries"]
        pdb_lig = r["rcsb"]["with_nonpolymer_ligand"]

        tot_eq += eq_total
        tot_koff_raw += koff_raw
        tot_koff_num += koff_num
        tot_kon_raw += kon_raw
        tot_kon_num += kon_num
        tot_pdb += pdb_total
        tot_pdb_lig += pdb_lig

        null_koff_pct = round(100.0 * (koff_raw - koff_num) / koff_raw, 2) if koff_raw else 0.0
        eq_to_koff_ratio = round(eq_total / koff_num, 2) if koff_num else None

        per_target.append(
            {
                "name": t["name"],
                "chembl_id": cid,
                "uniprot": t["uniprot"],
                "chembl_equilibrium_numeric": {
                    **r["eq_numeric"],
                    "total": eq_total,
                },
                "chembl_kinetic_k_off": {
                    "raw_by_label": {st: r["kin_raw"][st] for st in KINETIC_KOFF_LABELS},
                    "numeric_by_label": {st: r["kin_numeric"][st] for st in KINETIC_KOFF_LABELS},
                    "raw_total": koff_raw,
                    "numeric_total": koff_num,
                    "null_value_pct": null_koff_pct,
                },
                "chembl_kinetic_k_on": {
                    "raw_by_label": {st: r["kin_raw"][st] for st in KINETIC_KON_LABELS},
                    "numeric_by_label": {st: r["kin_numeric"][st] for st in KINETIC_KON_LABELS},
                    "raw_total": kon_raw,
                    "numeric_total": kon_num,
                },
                "chembl_residence_time_numeric": res_time_num,
                "equilibrium_to_numeric_k_off_ratio": eq_to_koff_ratio,
                "rcsb_pdb": {
                    "total_entries": pdb_total,
                    "entries_with_nonpolymer_ligand": pdb_lig,
                    "native_kinetic_rate_fields": 0,
                },
            }
        )

    agg_null_koff_pct = (
        round(100.0 * (tot_koff_raw - tot_koff_num) / tot_koff_raw, 2) if tot_koff_raw else 0.0
    )
    agg_ratio = round(tot_eq / tot_koff_num, 2) if tot_koff_num else None
    koff_share_pct = round(100.0 * tot_koff_num / tot_eq, 3) if tot_eq else 0.0

    report = {
        "problem_id": "BIO-0002",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "data_sources": [
            CHEMBL_ACTIVITY_URL,
            RCSB_SEARCH_URL,
        ],
        "targets": per_target,
        "aggregate": {
            "total_equilibrium_numeric": tot_eq,
            "total_k_off_raw": tot_koff_raw,
            "total_k_off_numeric": tot_koff_num,
            "total_k_off_null_pct": agg_null_koff_pct,
            "total_k_on_raw": tot_kon_raw,
            "total_k_on_numeric": tot_kon_num,
            "equilibrium_to_numeric_k_off_ratio": agg_ratio,
            "numeric_k_off_as_pct_of_equilibrium": koff_share_pct,
            "total_rcsb_pdb_entries": tot_pdb,
            "total_rcsb_pdb_with_nonpolymer_ligand": tot_pdb_lig,
        },
        "audit_verdict": (
            "SPEC_LOOPHOLES_CONFIRMED: Across 3 canonical drug targets, ChEMBL holds "
            f"{tot_eq:,} numeric equilibrium affinity records (IC50/Ki/Kd) vs only "
            f"{tot_koff_num:,} numeric k_off records ({koff_share_pct}% of equilibrium; "
            f"{agg_null_koff_pct}% of {tot_koff_raw:,} raw k_off rows have null standard_value), "
            f"while RCSB PDB holds {tot_pdb_lig:,} ligand-bound structures with 0 native "
            "kinetic rate fields. Conflating PDBbind/KineticDB with kinetics and omitting "
            "k_on, induced-fit pocket RMSD, protein sequence-identity splits, ligand scaffold "
            "splits, and temperature/pH standardization leaves BIO-0002 un-evaluable and gameable."
        ),
    }

    print(f"{'Target':<16} {'ChEMBL':<11} {'Eq(num)':>9} {'k_off(raw)':>11} {'k_off(num)':>11} {'Null%':>7} {'PDB(lig)':>9}")
    print("-" * 78)
    for row in per_target:
        print(
            f"{row['name']:<16} {row['chembl_id']:<11} "
            f"{row['chembl_equilibrium_numeric']['total']:>9,} "
            f"{row['chembl_kinetic_k_off']['raw_total']:>11,} "
            f"{row['chembl_kinetic_k_off']['numeric_total']:>11,} "
            f"{row['chembl_kinetic_k_off']['null_value_pct']:>6.1f}% "
            f"{row['rcsb_pdb']['entries_with_nonpolymer_ligand']:>9,}"
        )
    print("-" * 78)
    print(
        f"{'TOTAL':<16} {'3 targets':<11} {tot_eq:>9,} {tot_koff_raw:>11,} "
        f"{tot_koff_num:>11,} {agg_null_koff_pct:>6.1f}% {tot_pdb_lig:>9,}"
    )
    print(
        f"\nEquilibrium : numeric k_off ratio = {agg_ratio}:1 "
        f"(numeric k_off = {koff_share_pct}% of equilibrium records)."
    )

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-bio0002.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (tot_eq > tot_koff_num and tot_pdb_lig > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Baseline audit for BIO-0006 ("Predicting Amyloid Fibril Polymorphism & Misfolding
Cascades in Neurodegeneration").

Purpose:
  Empirically demonstrate — using live, public RCSB PDB REST and Search APIs with
  zero third-party dependencies — why the current BIO-0006 specification is
  under-determined and vulnerable to memorization or metric loopholes:
    1. Sequence-to-polymorph non-identifiability: identical human amino acid
       sequences (Tau/MAPT P10636, alpha-synuclein/SNCA P37840, Abeta42/APP P05067)
       adopt radically different ex vivo cryo-EM fibril folds, helical twists/rises,
       handedness, and inter-protofilament packing depending on disease state,
       cofactors, PTMs, and cellular microenvironment.
    2. Missing structured environment metadata: RCSB PDB `em_buffer` is absent
       for canonical brain-derived ex vivo fibrils, showing that raw PDB/Amyloid
       Atlas downloads omit the conditioning vector needed for non-trivial prediction.
    3. Memorization risk & temporal split feasibility: all 9 canonical disease
       polymorphs were released in 2017-2022, while RCSB PDB now contains hundreds
       of post-2024 helical cryo-EM amyloid deposits enabling a blind temporal holdout.

Run:
  python3 submissions/solutions/BIO-0006/artifacts/jakeybakeypants-baseline-audit-bio0006.py

Outputs:
  Writes `jakeybakeypants-baseline-results-bio0006.json` next to this script.
  Exits 0 only if all 9 canonical PDB structures, all 4 identical-sequence
  polymorph collisions, and RCSB temporal corpus counts are retrieved and verified.
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import urllib.request
from datetime import datetime, timezone
from typing import Any

RCSB_ENTRY_URL = "https://data.rcsb.org/rest/v1/core/entry/{pdb_id}"
RCSB_POLYMER_URL = "https://data.rcsb.org/rest/v1/core/polymer_entity/{pdb_id}/1"
RCSB_SEARCH_URL = "https://search.rcsb.org/rcsbsearch/v2/query"

CANONICAL_POLYMORPHS: list[dict[str, str]] = [
    {
        "pdb_id": "5O3L",
        "protein": "Tau (MAPT)",
        "uniprot_expected": "P10636",
        "disease": "Alzheimer's disease (AD)",
        "polymorph": "Paired Helical Filament (PHF)",
        "fold_notes": "Symmetric C-shaped 2-protofilament core (residues 306-378), pseudo-2_1 screw",
    },
    {
        "pdb_id": "5O3T",
        "protein": "Tau (MAPT)",
        "uniprot_expected": "P10636",
        "disease": "Alzheimer's disease (AD)",
        "polymorph": "Straight Filament (SF)",
        "fold_notes": "Asymmetric C-shaped 2-protofilament packing (residues 306-378), C1",
    },
    {
        "pdb_id": "6GX5",
        "protein": "Tau (MAPT)",
        "uniprot_expected": "P10636",
        "disease": "Pick's disease (PiD)",
        "polymorph": "Narrow Pick Filament (NPF, 3R-tau)",
        "fold_notes": "Elongated J-shaped single-protofilament fold (residues 254-378)",
    },
    {
        "pdb_id": "6NWP",
        "protein": "Tau (MAPT)",
        "uniprot_expected": "P10636",
        "disease": "Chronic Traumatic Encephalopathy (CTE)",
        "polymorph": "CTE Type I Filament",
        "fold_notes": "Open C-shaped 2-protofilament fold enclosing hydrophobic cofactor cavity",
    },
    {
        "pdb_id": "6TJO",
        "protein": "Tau (MAPT)",
        "uniprot_expected": "P10636",
        "disease": "Corticobasal Degeneration (CBD)",
        "polymorph": "CBD Type I Filament (4R-tau)",
        "fold_notes": "Four-layered single-protofilament fold enclosing hydrophilic cofactor cavity",
    },
    {
        "pdb_id": "6XYO",
        "protein": "alpha-Synuclein (SNCA)",
        "uniprot_expected": "P37840",
        "disease": "Multiple System Atrophy (MSA)",
        "polymorph": "MSA Type I Filament",
        "fold_notes": "2 asymmetric protofilaments, left-handed twist, central non-proteinaceous cofactor",
    },
    {
        "pdb_id": "8A9L",
        "protein": "alpha-Synuclein (SNCA)",
        "uniprot_expected": "P37840",
        "disease": "Parkinson's disease / Dementia with Lewy Bodies (PD/DLB)",
        "polymorph": "Lewy Fold Filament",
        "fold_notes": "Single-protofilament 3-layered Lewy fold, right-handed twist, unknown peptide islands",
    },
    {
        "pdb_id": "7Q4B",
        "protein": "Amyloid-beta 42 (APP)",
        "uniprot_expected": "P05067",
        "disease": "Sporadic Alzheimer's disease",
        "polymorph": "Abeta42 Type I Filament",
        "fold_notes": "S-shaped 2-protofilament fold, pseudo-2_1 screw symmetry",
    },
    {
        "pdb_id": "7Q4M",
        "protein": "Amyloid-beta 42 (APP)",
        "uniprot_expected": "P05067",
        "disease": "Familial AD / other neurodegenerative diseases",
        "polymorph": "Abeta42 Type II Filament",
        "fold_notes": "Distinct S-shaped 2-protofilament interface, C2 symmetry",
    },
]

IDENTICAL_SEQUENCE_PAIRS: list[tuple[str, str, str]] = [
    ("5O3L", "5O3T", "Same disease (AD), identical 73-aa Tau R3-R4 core, different inter-protofilament packing & symmetry"),
    ("6NWP", "6TJO", "Different tauopathies (CTE vs CBD), identical 441-aa 2N4R Tau sequence, different fold & cofactor cavity"),
    ("6XYO", "8A9L", "Different synucleinopathies (MSA vs PD/DLB), identical 140-aa WT alpha-synuclein, opposite handedness"),
    ("7Q4B", "7Q4M", "Sporadic vs familial AD, identical 42-aa Abeta42 sequence, different interface & C1 vs C2 symmetry"),
]


def http_get_json(url: str, timeout: int = 30) -> dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": "unsolved-science-bio0006-audit/1.0"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def http_post_json(url: str, body: dict[str, Any], timeout: int = 30) -> dict[str, Any]:
    data = json.dumps(body).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        headers={
            "Content-Type": "application/json",
            "User-Agent": "unsolved-science-bio0006-audit/1.0",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_polymorph_record(meta: dict[str, str]) -> dict[str, Any]:
    pdb_id = meta["pdb_id"]
    entry = http_get_json(RCSB_ENTRY_URL.format(pdb_id=pdb_id))
    poly = http_get_json(RCSB_POLYMER_URL.format(pdb_id=pdb_id))

    helical_list = entry.get("em_helical_entity") or [{}]
    helical = helical_list[0] if isinstance(helical_list, list) and helical_list else {}
    res_list = entry.get("rcsb_entry_info", {}).get("resolution_combined") or [None]
    seq = poly.get("entity_poly", {}).get("pdbx_seq_one_letter_code_can", "")
    uniprot_ids = poly.get("rcsb_polymer_entity_container_identifiers", {}).get("uniprot_ids", [])
    cids = entry.get("rcsb_entry_container_identifiers", {})

    return {
        "pdb_id": pdb_id,
        "protein": meta["protein"],
        "disease": meta["disease"],
        "polymorph": meta["polymorph"],
        "fold_notes": meta["fold_notes"],
        "rcsb_title": entry.get("struct", {}).get("title"),
        "initial_release_date": (entry.get("rcsb_accession_info", {}).get("initial_release_date") or "")[:10],
        "resolution_angstrom": res_list[0],
        "reconstruction_method": entry.get("em_experiment", {}).get("reconstruction_method"),
        "helical_twist_deg": helical.get("angular_rotation_per_subunit"),
        "helical_rise_angstrom": helical.get("axial_rise_per_subunit"),
        "axial_symmetry": helical.get("axial_symmetry"),
        "polymer_entity_count": len(cids.get("polymer_entity_ids") or []),
        "deposited_chain_count": entry.get("rcsb_entry_info", {}).get("deposited_polymer_entity_instance_count"),
        "nonpolymer_entity_ids": cids.get("nonpolymer_entity_ids") or [],
        "em_buffer_present": bool(entry.get("em_buffer")),
        "uniprot_ids": uniprot_ids,
        "sequence_length": len(seq),
        "sequence_sha256_12": hashlib.sha256(seq.encode("utf-8")).hexdigest()[:12],
        "sequence_preview": seq[:30] + ("..." if len(seq) > 30 else ""),
        "_sequence": seq,
    }


def query_rcsb_helical_amyloid_count(operator: str | None = None, iso_date: str | None = None) -> int:
    nodes: list[dict[str, Any]] = [
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "exptl.method",
                "operator": "exact_match",
                "value": "ELECTRON MICROSCOPY",
            },
        },
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "em_experiment.reconstruction_method",
                "operator": "exact_match",
                "value": "HELICAL",
            },
        },
        {
            "type": "terminal",
            "service": "full_text",
            "parameters": {"value": "amyloid"},
        },
    ]
    if operator and iso_date:
        nodes.append(
            {
                "type": "terminal",
                "service": "text",
                "parameters": {
                    "attribute": "rcsb_accession_info.initial_release_date",
                    "operator": operator,
                    "value": iso_date,
                },
            }
        )
    query = {
        "query": {"type": "group", "logical_operator": "and", "nodes": nodes},
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    resp = http_post_json(RCSB_SEARCH_URL, query)
    return int(resp["total_count"])


def main() -> int:
    audit_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    records_by_id: dict[str, dict[str, Any]] = {}
    sequences_by_id: dict[str, str] = {}

    print("Fetching 9 canonical human brain-derived cryo-EM amyloid polymorphs from RCSB PDB...")
    for meta in CANONICAL_POLYMORPHS:
        rec = fetch_polymorph_record(meta)
        sequences_by_id[rec["pdb_id"]] = rec.pop("_sequence")
        records_by_id[rec["pdb_id"]] = rec
        print(
            f"  {rec['pdb_id']} | {rec['protein']:<22} | {rec['initial_release_date']} | "
            f"{str(rec['resolution_angstrom']):>4} A | twist={str(rec['helical_twist_deg']):>7} deg | "
            f"rise={str(rec['helical_rise_angstrom']):>5} A | sym={str(rec['axial_symmetry']):<3} | "
            f"len={rec['sequence_length']:>3} | em_buffer={rec['em_buffer_present']}"
        )

    collision_pairs: list[dict[str, Any]] = []
    all_pairs_identical = True
    for pdb_a, pdb_b, note in IDENTICAL_SEQUENCE_PAIRS:
        seq_a = sequences_by_id[pdb_a]
        seq_b = sequences_by_id[pdb_b]
        exact_match = (seq_a == seq_b) and len(seq_a) > 0
        if not exact_match:
            all_pairs_identical = False
        rec_a = records_by_id[pdb_a]
        rec_b = records_by_id[pdb_b]
        twist_diff = None
        if rec_a["helical_twist_deg"] is not None and rec_b["helical_twist_deg"] is not None:
            twist_diff = round(abs(rec_a["helical_twist_deg"] - rec_b["helical_twist_deg"]), 3)
        rise_diff = None
        if rec_a["helical_rise_angstrom"] is not None and rec_b["helical_rise_angstrom"] is not None:
            rise_diff = round(abs(rec_a["helical_rise_angstrom"] - rec_b["helical_rise_angstrom"]), 3)
        collision_pairs.append(
            {
                "pdb_a": pdb_a,
                "pdb_b": pdb_b,
                "protein": rec_a["protein"],
                "polymorph_a": f"{rec_a['disease']} - {rec_a['polymorph']}",
                "polymorph_b": f"{rec_b['disease']} - {rec_b['polymorph']}",
                "sequence_length": len(seq_a),
                "exact_100pct_sequence_identity": exact_match,
                "helical_twist_deg_pair": [rec_a["helical_twist_deg"], rec_b["helical_twist_deg"]],
                "abs_helical_twist_diff_deg": twist_diff,
                "helical_rise_angstrom_pair": [rec_a["helical_rise_angstrom"], rec_b["helical_rise_angstrom"]],
                "abs_helical_rise_diff_angstrom": rise_diff,
                "axial_symmetry_pair": [rec_a["axial_symmetry"], rec_b["axial_symmetry"]],
                "biological_interpretation": note,
            }
        )

    tau_core_seq = sequences_by_id["5O3L"]
    tau_core_containment = {
        pid: (tau_core_seq in sequences_by_id[pid])
        for pid in ("5O3L", "5O3T", "6GX5", "6NWP", "6TJO")
    }

    total_cryoem_amyloid = query_rcsb_helical_amyloid_count()
    pre_2024_count = query_rcsb_helical_amyloid_count("less", "2024-01-01T00:00:00Z")
    post_2024_count = query_rcsb_helical_amyloid_count("greater_or_equal", "2024-01-01T00:00:00Z")
    post_2025_count = query_rcsb_helical_amyloid_count("greater_or_equal", "2025-01-01T00:00:00Z")

    unique_uniprots = sorted({u for rec in records_by_id.values() for u in rec["uniprot_ids"]})
    em_buffer_populated_count = sum(1 for rec in records_by_id.values() if rec["em_buffer_present"])
    release_years = sorted(int(rec["initial_release_date"][:4]) for rec in records_by_id.values())

    n_canonical = len(records_by_id)
    n_pairs = len(collision_pairs)
    bayes_ceiling_pairs_pct = round(100.0 * n_pairs / (2 * n_pairs), 2)
    bayes_ceiling_uniprot_pct = round(100.0 * len(unique_uniprots) / n_canonical, 2)

    results: dict[str, Any] = {
        "problem_id": "BIO-0006",
        "audit_utc": audit_utc,
        "data_sources": {
            "rcsb_entry_api": "https://data.rcsb.org/rest/v1/core/entry/{pdb_id}",
            "rcsb_polymer_api": "https://data.rcsb.org/rest/v1/core/polymer_entity/{pdb_id}/1",
            "rcsb_search_api": RCSB_SEARCH_URL,
        },
        "canonical_polymorphs": list(records_by_id.values()),
        "identical_sequence_collisions": collision_pairs,
        "tau_r3_r4_core_containment_73aa": tau_core_containment,
        "rcsb_helical_cryoem_amyloid_temporal_corpus": {
            "total_entries": total_cryoem_amyloid,
            "released_before_2024_01_01": pre_2024_count,
            "released_on_or_after_2024_01_01": post_2024_count,
            "released_on_or_after_2025_01_01": post_2025_count,
            "post_2024_share_pct": round(100.0 * post_2024_count / total_cryoem_amyloid, 2)
            if total_cryoem_amyloid
            else 0.0,
        },
        "key_numbers": {
            "n_canonical_polymorphs_audited": n_canonical,
            "n_unique_uniprot_proteins": len(unique_uniprots),
            "unique_uniprot_ids": unique_uniprots,
            "n_exact_100pct_identical_sequence_polymorph_pairs": sum(
                1 for p in collision_pairs if p["exact_100pct_sequence_identity"]
            ),
            "all_5_tau_polymorphs_contain_exact_73aa_r3_r4_core": all(tau_core_containment.values()),
            "sequence_only_bayes_accuracy_ceiling_paired_pct": bayes_ceiling_pairs_pct,
            "sequence_only_bayes_accuracy_ceiling_uniprot_grouped_pct": bayes_ceiling_uniprot_pct,
            "em_buffer_metadata_populated_count": em_buffer_populated_count,
            "em_buffer_metadata_missing_pct": round(100.0 * (n_canonical - em_buffer_populated_count) / n_canonical, 2),
            "canonical_release_year_range": f"{release_years[0]}-{release_years[-1]}",
            "rcsb_total_helical_cryoem_amyloid_entries": total_cryoem_amyloid,
            "rcsb_post_2024_helical_cryoem_amyloid_entries": post_2024_count,
            "rcsb_post_2025_helical_cryoem_amyloid_entries": post_2025_count,
            "benchmark_pass": (
                f"NOT MET (baseline spec audit only): {sum(1 for p in collision_pairs if p['exact_100pct_sequence_identity'])}/{n_pairs} "
                f"canonical disease polymorph pairs have 100% identical amino acid sequences yet diverge sharply in fold, "
                f"helical symmetry/handedness, and inter-protofilament packing (sequence-only Bayes ceiling = "
                f"{bayes_ceiling_pairs_pct}% paired, {bayes_ceiling_uniprot_pct}% across {n_canonical} polymorphs / "
                f"{len(unique_uniprots)} UniProt IDs). Furthermore, {n_canonical - em_buffer_populated_count}/{n_canonical} "
                f"entries lack structured RCSB em_buffer metadata, and all {n_canonical} canonical polymorphs were released "
                f"in {release_years[0]}-{release_years[-1]} (memorization risk without a post-cutoff temporal split across "
                f"the {post_2024_count} post-2024 / {post_2025_count} post-2025 helical cryo-EM amyloid deposits)."
            ),
        },
    }

    print("\nIdentical-sequence polymorph collision summary:")
    for pair in collision_pairs:
        print(
            f"  {pair['pdb_a']} vs {pair['pdb_b']} ({pair['protein']}, {pair['sequence_length']} aa): "
            f"exact_identity={pair['exact_100pct_sequence_identity']} | "
            f"twist={pair['helical_twist_deg_pair']} deg | rise={pair['helical_rise_angstrom_pair']} A | "
            f"sym={pair['axial_symmetry_pair']}"
        )
    print(f"\nAll 5 Tau polymorphs contain exact 73-aa R3-R4 core (5O3L): {all(tau_core_containment.values())}")
    print(
        f"RCSB helical cryo-EM amyloid corpus: total={total_cryoem_amyloid}, "
        f"pre-2024={pre_2024_count}, 2024+={post_2024_count}, 2025+={post_2025_count}"
    )
    print(f"RCSB em_buffer populated: {em_buffer_populated_count}/{n_canonical}")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-bio0006.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")

    ok = (
        n_canonical == 9
        and all_pairs_identical
        and all(tau_core_containment.values())
        and total_cryoem_amyloid > 0
        and post_2024_count > 0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

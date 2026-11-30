#!/usr/bin/env python3
"""
Baseline structural-biology audit for BIO-0004 ("Atomic-Accuracy 3D RNA
Tertiary Structure & Riboswitch Folding Prediction (< 2 A RMSD)").

Catalog verification criteria as written:
  "Median all-atom RMSD < 2.0 A and lDDT > 0.85 on blind CASP-RNA /
   RNA-Puzzles targets."
  verifier_repo: verifiers/pending/bio-0004-rna-3d (not implemented)

Why this baseline audit is needed:
  Despite being tagged `verified_spec`, the BIO-0004 verification criterion
  leaves five major loopholes open:
    1. No CASP edition / RNA-Puzzles round or PDB temporal training cutoff date.
    2. No sequence-identity or Rfam-family homology exclusion (allowing
       template memorization of homologous PDB RNA folds).
    3. No riboswitch apo-vs-holo conformational state or ligand-pocket
       evaluation protocol.
    4. No specification of Mg2+/metal-ion or modified/non-standard nucleotide
       handling in all-atom RMSD / lDDT scoring.
    5. No heavy-atom vs. all-atom definition, top-1 vs. best-of-N selection
       rule, stereochemical clashscore/INF guardrail, or registered verifier.

This zero-dependency (Python 3.12 stdlib only) script queries two live public
RCSB PDB APIs:
  1. RCSB Data GraphQL API (https://data.rcsb.org/graphql) for five canonical
     riboswitch / pseudoknot RNA crystal structures:
       - 2GIS (SAM-I riboswitch)
       - 2GDI (TPP riboswitch)
       - 1Y27 (Guanine riboswitch)
       - 3IRW (c-di-GMP riboswitch)
       - 4ENC (Fluoride riboswitch)
  2. RCSB Search API v2 (https://search.rcsb.org/rcsbsearch/v2/query) to
     quantify live RNA-only vs. protein-containing PDB entry counts.

Run:
  python3 jakeybakeypants-baseline-audit-bio0004.py

Writes jakeybakeypants-baseline-results-bio0004.json next to this script.
Exits 0 only if all 5 PDB entries and both live PDB counts succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import statistics
import urllib.request

PANEL = [
    ("2GIS", "SAM-I riboswitch", "SAM"),
    ("2GDI", "TPP riboswitch", "TPP"),
    ("1Y27", "Guanine riboswitch", "GUN"),
    ("3IRW", "c-di-GMP riboswitch", "C2E"),
    ("4ENC", "Fluoride riboswitch (pseudoknot)", "F"),
]

HEADERS = {
    "User-Agent": "unsolved-science-bio0004-audit/1.0",
    "Content-Type": "application/json",
    "Accept": "application/json",
}

GRAPHQL_QUERY = """
query($ids: [String!]!) {
  entries(entry_ids: $ids) {
    rcsb_id
    struct { title }
    rcsb_accession_info { initial_release_date }
    rcsb_entry_info {
      resolution_combined
      experimental_method
      polymer_entity_count_RNA
      nonpolymer_entity_count
    }
    polymer_entities {
      entity_poly {
        rcsb_entity_polymer_type
        rcsb_sample_sequence_length
        rcsb_non_std_monomers
      }
    }
    nonpolymer_entities {
      pdbx_entity_nonpoly { comp_id name }
    }
  }
}
"""

METAL_ION_IDS = {"MG", "K", "NA", "CA", "ZN", "MN", "BA", "SR", "IRI", "CO", "CS"}


def post_json(url: str, payload: dict) -> dict:
    req = urllib.request.Request(
        url,
        data=json.dumps(payload).encode("utf-8"),
        headers=HEADERS,
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_pdb_count(query: dict) -> int:
    resp = post_json(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        {
            "query": query,
            "return_type": "entry",
            "request_options": {"return_counts": True},
        },
    )
    return int(resp["total_count"])


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    ids = [p[0] for p in PANEL]
    meta = {pdb_id: (label, cognate) for pdb_id, label, cognate in PANEL}

    gql = post_json(
        "https://data.rcsb.org/graphql",
        {"query": GRAPHQL_QUERY, "variables": {"ids": ids}},
    )
    entries = {e["rcsb_id"]: e for e in gql["data"]["entries"]}

    rna_only_count = fetch_pdb_count(
        {
            "type": "group",
            "logical_operator": "and",
            "nodes": [
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "rcsb_entry_info.polymer_entity_count_RNA",
                        "operator": "greater",
                        "value": 0,
                    },
                },
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                        "operator": "equals",
                        "value": 0,
                    },
                },
            ],
        }
    )
    protein_count = fetch_pdb_count(
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                "operator": "greater",
                "value": 0,
            },
        }
    )

    records: dict[str, dict] = {}
    print(
        f"{'PDB':<6} {'RES(A)':<8} {'LEN(nt)':<8} {'RELEASE':<12} "
        f"{'NONSTD_NT':<14} {'MG2+':<6} {'LIGANDS/IONS'}"
    )
    print("-" * 82)

    for pdb_id in ids:
        e = entries[pdb_id]
        label, cognate = meta[pdb_id]
        info = e["rcsb_entry_info"]
        rna_polys = [
            p["entity_poly"]
            for p in (e.get("polymer_entities") or [])
            if p["entity_poly"].get("rcsb_entity_polymer_type") == "RNA"
        ]
        has_protein_chaperone = any(
            p["entity_poly"].get("rcsb_entity_polymer_type") == "Protein"
            for p in (e.get("polymer_entities") or [])
        )
        pe = rna_polys[0]
        res = float(info["resolution_combined"][0])
        length = int(pe["rcsb_sample_sequence_length"])
        nonstd = sorted(set(pe.get("rcsb_non_std_monomers") or []))
        nonpoly = [
            {
                "comp_id": n["pdbx_entity_nonpoly"]["comp_id"],
                "name": n["pdbx_entity_nonpoly"]["name"],
            }
            for n in (e.get("nonpolymer_entities") or [])
        ]
        comp_ids = sorted(n["comp_id"] for n in nonpoly)
        has_mg = "MG" in comp_ids
        has_cognate = cognate in comp_ids
        ions_present = [c for c in comp_ids if c in METAL_ION_IDS]
        release_date = str(e["rcsb_accession_info"]["initial_release_date"])[:10]

        records[pdb_id] = {
            "label": label,
            "title": e["struct"]["title"],
            "experimental_method": info["experimental_method"],
            "resolution_angstrom": round(res, 3),
            "rna_length_nt": length,
            "initial_release_date": release_date,
            "non_standard_nucleotides": nonstd,
            "has_co_crystallized_protein": has_protein_chaperone,
            "cognate_ligand_id": cognate,
            "cognate_ligand_present": has_cognate,
            "has_mg_ion": has_mg,
            "ions_present": ions_present,
            "nonpolymer_components": sorted(nonpoly, key=lambda x: x["comp_id"]),
        }
        print(
            f"{pdb_id:<6} {res:<8.3f} {length:<8d} {release_date:<12} "
            f"{(','.join(nonstd) if nonstd else 'none'):<14} "
            f"{('YES' if has_mg else 'NO'):<6} {', '.join(comp_ids)}"
        )

    resolutions = [r["resolution_angstrom"] for r in records.values()]
    lengths = [r["rna_length_nt"] for r in records.values()]
    n_res_gt_2 = sum(1 for r in resolutions if r > 2.0)
    n_with_mg = sum(1 for r in records.values() if r["has_mg_ion"])
    n_with_nonstd = sum(1 for r in records.values() if r["non_standard_nucleotides"])
    n_with_cognate = sum(1 for r in records.values() if r["cognate_ligand_present"])

    key_numbers = {
        "n_canonical_riboswitches_audited": len(records),
        "pdb_rna_only_entries_live": rna_only_count,
        "pdb_protein_entries_live": protein_count,
        "protein_to_rna_only_ratio": round(protein_count / rna_only_count, 2),
        "median_resolution_angstrom": round(statistics.median(resolutions), 3),
        "min_resolution_angstrom": min(resolutions),
        "max_resolution_angstrom": max(resolutions),
        "entries_with_resolution_gt_2_0_angstrom": n_res_gt_2,
        "median_rna_length_nt": int(statistics.median(lengths)),
        "min_rna_length_nt": min(lengths),
        "max_rna_length_nt": max(lengths),
        "entries_with_cognate_ligand_holo": n_with_cognate,
        "entries_with_coordinated_mg2_ion": n_with_mg,
        "entries_with_non_standard_nucleotides": n_with_nonstd,
        "benchmark_pass": (
            f"NOT MET (baseline audit only): Across {len(records)} canonical riboswitch crystal "
            f"structures in RCSB PDB, {n_res_gt_2}/{len(records)} have experimental resolution > 2.0 A "
            f"(median {statistics.median(resolutions):.2f} A, range {min(resolutions):.2f}-{max(resolutions):.2f} A), "
            f"{n_with_cognate}/{len(records)} are holo ligand-bound states, "
            f"{n_with_mg}/{len(records)} coordinate structural Mg2+ ions, and "
            f"{n_with_nonstd}/{len(records)} contain non-standard nucleotides (CCC/GTP/GDP). "
            f"Meanwhile, RCSB PDB holds {rna_only_count} RNA-only entries vs. {protein_count} protein entries "
            f"({protein_count / rna_only_count:.1f}x scarcity). Without temporal cutoffs, Rfam/homology splits, "
            "apo-vs-holo riboswitch scoring, ion/modified-nucleotide rules, and a registered verifier, "
            "BIO-0004's single '< 2.0 A RMSD and lDDT > 0.85' criterion remains loophole-prone."
        ),
    }

    results = {
        "problem_id": "BIO-0004",
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "rcsb_graphql": "https://data.rcsb.org/graphql",
            "rcsb_search_v2": "https://search.rcsb.org/rcsbsearch/v2/query",
        },
        "key_numbers": key_numbers,
        "structures": records,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-bio0004.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nLive PDB counts: {rna_only_count} RNA-only vs. {protein_count} protein ({protein_count / rna_only_count:.1f}x)")
    print(f"Wrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(records) == len(PANEL) and rna_only_count > 0 and protein_count > 0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

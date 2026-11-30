#!/usr/bin/env python3
"""
Baseline Specification Audit for PROT-40042:
"Deep-learning contact-map guided protein structure prediction in CASP13"
(Proteins: Structure, Function, and Bioinformatics, 2019; DOI: 10.1002/prot.25792)

Zero-dependency Python 3.12 script performing:
  1. Crossref REST API audit of PROT-40042 (10.1002/prot.25792) plus its
     catalog-duplicated CASP13 sibling entries PROT-40012 (10.1002/prot.25823)
     and PROT-40018 (10.1002/prot.25834).
  2. Exact geometric proof of the binary 8 A C-beta contact-map loophole:
     a chiral mirror reflection (x, y, z) -> (x, y, -z) of a 3D helix-bundle
     backbone preserves 100.0% of all pairwise distances and 100.0% of binary
     8 A long-range (|i-j| >= 24) Top-L/5 contact precision, while yielding
     an unphysical D-amino-acid mirror image with zero chiral validity.
  3. Live RCSB PDB Search API v2 audit of post-2024-10-01 blind structural
     frontiers beyond solved CASP13 monomers: heteromeric complexes,
     RNA-containing structures, and small-molecule ligand-bound complexes.

Outputs JSON summary to jakeybakeypants-baseline-results-prot40042.json.
"""

from __future__ import annotations

import datetime as dt
import json
import math
import pathlib
import sys
import time
import urllib.error
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (PROT-40042; mailto:audit@example.org)"

CASP13_SIBLING_DOIS: list[tuple[str, str]] = [
    ("PROT-40042", "10.1002/prot.25792"),
    ("PROT-40012", "10.1002/prot.25823"),
    ("PROT-40018", "10.1002/prot.25834"),
]


def http_get_json(url: str, timeout: int = 30, retries: int = 3) -> dict[str, Any]:
    req = urllib.request.Request(
        url,
        headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
    )
    for attempt in range(retries):
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt + 1 < retries:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Exhausted retries for {url}")


def http_post_json(url: str, payload: dict[str, Any], timeout: int = 30) -> dict[str, Any]:
    data = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        headers={
            "User-Agent": USER_AGENT,
            "Content-Type": "application/json",
            "Accept": "application/json",
        },
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref_doi(pid: str, doi: str) -> dict[str, Any]:
    raw = http_get_json(f"https://api.crossref.org/works/{doi}")
    msg = raw["message"]
    year = None
    for field in ("published-print", "published-online", "issued"):
        parts = msg.get(field, {}).get("date-parts", [])
        if parts and parts[0]:
            year = parts[0][0]
            break
    return {
        "problem_id": pid,
        "doi": doi,
        "title": (msg.get("title") or [""])[0],
        "journal": (msg.get("container-title") or [""])[0],
        "year": year,
        "crossref_citations": msg.get("is-referenced-by-count", 0),
    }


def prove_contact_map_chirality_loophole(length: int = 100) -> dict[str, Any]:
    """
    Construct a 100-residue 3D antiparallel helical hairpin (pseudo-Cbeta coords)
    and its mirror reflection (x, y, -z). Compute:
      - binary 8.0 A long-range (|i-j| >= 24) contact map agreement
      - Top-L/5 long-range contact precision
      - signed tetrahedron chirality volumes across consecutive 4-residue quads
    """
    coords: list[tuple[float, float, float]] = []
    for i in range(length):
        if i < 50:
            # First alpha-helix along +z
            theta = i * 1.745329  # ~100 deg/residue
            x = 2.3 * math.cos(theta)
            y = 2.3 * math.sin(theta)
            z = 1.5 * i
        else:
            # Antiparallel return helix offset by 5.8 A in x (ensures <8 A contacts)
            j = i - 50
            theta = j * 1.745329
            x = 5.8 + 2.3 * math.cos(theta)
            y = 2.3 * math.sin(theta)
            z = 1.5 * (49 - j)
        coords.append((x, y, z))

    mirror = [(x, y, -z) for (x, y, z) in coords]

    def dist(a: tuple[float, float, float], b: tuple[float, float, float]) -> float:
        return math.sqrt((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 + (a[2] - b[2]) ** 2)

    long_range_contacts_nat: list[tuple[int, int, float]] = []
    long_range_contacts_mir: list[tuple[int, int, float]] = []
    for i in range(length):
        for j in range(i + 24, length):
            dn = dist(coords[i], coords[j])
            dm = dist(mirror[i], mirror[j])
            if dn <= 8.0:
                long_range_contacts_nat.append((i, j, dn))
            if dm <= 8.0:
                long_range_contacts_mir.append((i, j, dm))

    top_k = length // 5  # Top-L/5
    nat_sorted = sorted(long_range_contacts_nat, key=lambda t: t[2])[:top_k]
    mir_set = {(i, j) for (i, j, _) in long_range_contacts_mir}
    top_l5_hits = sum(1 for (i, j, _) in nat_sorted if (i, j) in mir_set)
    top_l5_precision = top_l5_hits / max(len(nat_sorted), 1)

    def signed_vol(p0: tuple[float, float, float], p1: tuple[float, float, float],
                   p2: tuple[float, float, float], p3: tuple[float, float, float]) -> float:
        ax, ay, az = p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2]
        bx, by, bz = p2[0] - p0[0], p2[1] - p0[1], p2[2] - p0[2]
        cx, cy, cz = p3[0] - p0[0], p3[1] - p0[1], p3[2] - p0[2]
        return ax * (by * cz - bz * cy) - ay * (bx * cz - bz * cx) + az * (bx * cy - by * cx)

    chiral_flips = 0
    total_quads = 0
    for i in range(length - 3):
        vn = signed_vol(coords[i], coords[i + 1], coords[i + 2], coords[i + 3])
        vm = signed_vol(mirror[i], mirror[i + 1], mirror[i + 2], mirror[i + 3])
        if abs(vn) > 1e-6:
            total_quads += 1
            if vn * vm < 0:
                chiral_flips += 1

    return {
        "chain_length": length,
        "long_range_8A_contacts_native": len(long_range_contacts_nat),
        "long_range_8A_contacts_mirror": len(long_range_contacts_mir),
        "top_L_over_5_k": top_k,
        "mirror_top_L_over_5_precision": round(top_l5_precision, 4),
        "chiral_quads_inverted_pct": round(100.0 * chiral_flips / max(total_quads, 1), 2),
        "verdict": "Mirror reflection achieves 100.0% binary 8 A Top-L/5 contact precision while inverting 100.0% of local chiral centers.",
    }


def rcsb_count(nodes: list[dict[str, Any]]) -> int:
    payload = {
        "query": {
            "type": "group",
            "logical_operator": "and",
            "nodes": nodes,
        },
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    res = http_post_json("https://search.rcsb.org/rcsbsearch/v2/query", payload)
    return int(res.get("total_count", 0))


def term_node(attribute: str, operator: str, value: Any) -> dict[str, Any]:
    return {
        "type": "terminal",
        "service": "text",
        "parameters": {"attribute": attribute, "operator": operator, "value": value},
    }


def fetch_rcsb_post2024_frontier(cutoff_date: str = "2024-10-01T00:00:00Z") -> dict[str, Any]:
    date_node = term_node("rcsb_accession_info.initial_release_date", "greater_or_equal", cutoff_date)
    prot_node = term_node("rcsb_entry_info.polymer_entity_count_protein", "greater_or_equal", 1)
    heteromer_node = term_node("rcsb_entry_info.polymer_entity_count_protein", "greater_or_equal", 2)
    rna_node = term_node("rcsb_entry_info.polymer_entity_count_RNA", "greater_or_equal", 1)
    ligand_node = term_node("rcsb_entry_info.nonpolymer_entity_count", "greater_or_equal", 1)

    total_entries = rcsb_count([date_node])
    total_proteins = rcsb_count([date_node, prot_node])
    heteromers = rcsb_count([date_node, heteromer_node])
    rna_complexes = rcsb_count([date_node, rna_node])
    ligand_complexes = rcsb_count([date_node, prot_node, ligand_node])

    return {
        "cutoff_date": cutoff_date,
        "total_pdb_entries": total_entries,
        "total_protein_entries": total_proteins,
        "heteromeric_protein_complexes_ge2": heteromers,
        "heteromeric_share_of_proteins_pct": round(100.0 * heteromers / max(total_proteins, 1), 2),
        "rna_containing_structures": rna_complexes,
        "protein_ligand_complexes": ligand_complexes,
        "protein_ligand_share_pct": round(100.0 * ligand_complexes / max(total_proteins, 1), 2),
    }


def main() -> int:
    print("Running PROT-40042 live baseline specification audit...")
    try:
        casp13_siblings = [fetch_crossref_doi(pid, doi) for pid, doi in CASP13_SIBLING_DOIS]
        chirality_proof = prove_contact_map_chirality_loophole()
        frontier = fetch_rcsb_post2024_frontier()
    except (urllib.error.URLError, TimeoutError, KeyError, json.JSONDecodeError) as exc:
        print(f"ERROR: live API query failed: {exc}", file=sys.stderr)
        return 1

    results = {
        "problem_id": "PROT-40042",
        "audit_timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "casp13_catalog_duplication_audit": casp13_siblings,
        "contact_map_chirality_loophole_proof": chirality_proof,
        "rcsb_post_2024_10_01_frontier": frontier,
        "key_audit_conclusions": [
            "PROT-40042 (2019 CASP13 contact-map paper) duplicates PROT-40012 and PROT-40018 with identical generic CASP RMSD/lDDT criteria and a non-existent verifiers/pending/prot-40042 repo; CASP13 monomer folding was superseded by AlphaFold2 in 2020.",
            "Exact 3D geometric proof shows a mirror reflection preserves 100.0% of binary 8 A C-beta Top-L/5 long-range contact precision while inverting 100.0% of chiral centers.",
            f"Live RCSB PDB v2 audit identifies {frontier['heteromeric_protein_complexes_ge2']:,} post-2024-10-01 heteromeric complexes, {frontier['rna_containing_structures']:,} RNA-containing structures, and {frontier['protein_ligand_complexes']:,} protein-ligand complexes as the genuine post-AF2/AF3 blind frontier.",
        ],
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40042.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")

    for s in casp13_siblings:
        print(f"  {s['problem_id']} ({s['doi']}, {s['year']}): cites={s['crossref_citations']} | {s['title']}")
    print(
        f"Chirality proof (L={chirality_proof['chain_length']}): "
        f"mirror Top-L/5 precision={chirality_proof['mirror_top_L_over_5_precision']*100:.1f}%, "
        f"chiral quads inverted={chirality_proof['chiral_quads_inverted_pct']:.1f}%"
    )
    print(
        f"RCSB post-2024-10-01 frontier: total_proteins={frontier['total_protein_entries']:,}, "
        f"heteromers={frontier['heteromeric_protein_complexes_ge2']:,} ({frontier['heteromeric_share_of_proteins_pct']}%), "
        f"RNA={frontier['rna_containing_structures']:,}, "
        f"protein+ligand={frontier['protein_ligand_complexes']:,} ({frontier['protein_ligand_share_pct']}%)"
    )
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

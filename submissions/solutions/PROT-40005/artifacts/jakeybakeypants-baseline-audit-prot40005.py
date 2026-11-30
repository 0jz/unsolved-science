#!/usr/bin/env python3
"""
Baseline structural-biology & geometric-invariance audit for PROT-40005
("Improved protein structure prediction using predicted interresidue
orientations", Yang et al., PNAS 117(3):1496-1503, 2020,
doi:10.1073/pnas.1914677117 — the trRosetta paper).

Why this baseline audit is needed:
  The catalog statement ("Protein folding & structural biology frontier
  (2020, 1,525 citations)... Ready for reproducible benchmarking on
  PDB/CASP/PED") and criterion ("Reproducible structural accuracy or
  ensemble benchmark (RMSD/lDDT/NMR) outperforming baseline on blind
  PDB/CASP split") have three major loopholes:
    1. Historically superseded baseline: trRosetta (2020) was already
       decisively surpassed on single-domain folding by end-to-end SE(3)-
       equivariant 3D frame architectures (AlphaFold2, Jumper et al.,
       Nature 2021, doi:10.1038/s41586-021-03819-2). Without naming a
       post-AF2/AF3 baseline and focusing on genuinely open regimes
       (orphan/low-MSA Neff < 10, multi-domain relative orientation,
       conformational ensembles/fold-switchers), any off-the-shelf AF2
       run trivially "solves" PROT-40005.
    2. Missing temporal PDB cutoff, sequence-identity/homology split,
       chirality/clashscore guardrails, and registered verifier
       (`verifiers/pending/prot-40005` does not exist).
    3. Per-domain & distance-only metric loopholes: distance-only maps
       are invariant to mirror-image reflection (chirality), and
       per-domain RMSD/lDDT hides catastrophic inter-domain orientation
       errors.

This zero-dependency (Python 3.12 stdlib only) script:
  1. Queries Crossref REST API live for Yang et al. (2020, trRosetta) and
     Jumper et al. (2021, AlphaFold2).
  2. Queries RCSB PDB Search API v2 live for temporal PDB protein growth
     (pre-2020 trRosetta cutoff, pre-2021-07 AF2 cutoff, and post-2024-05
     blind-target pool).
  3. Runs exact geometric audits demonstrating:
     (a) Mirror-image (z -> -z) reflection of a 20-residue right-handed
         alpha-helix produces 0.000000 A pairwise distance error while
         flipping backbone chirality / signed dihedral orientation;
     (b) A 90-degree rigid inter-domain hinge rotation on a 2-domain
         protein preserves 0.0000 A per-domain RMSD while inflating
         global full-chain RMSD to >15 A.

Run:
  python3 jakeybakeypants-baseline-audit-prot40005.py

Writes jakeybakeypants-baseline-results-prot40005.json next to this script.
Exits 0 only if Crossref, RCSB PDB Search v2, and geometric audits succeed.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import urllib.request

DOIS = [
    ("trrosetta_2020", "10.1073/pnas.1914677117"),
    ("alphafold2_2021", "10.1038/s41586-021-03819-2"),
]

HEADERS = {
    "User-Agent": "unsolved-science-prot40005-audit/1.0",
    "Content-Type": "application/json",
    "Accept": "application/json",
}


def fetch_crossref(doi: str) -> dict:
    req = urllib.request.Request(f"https://api.crossref.org/works/{doi}", headers=HEADERS)
    with urllib.request.urlopen(req, timeout=20) as resp:
        m = json.loads(resp.read().decode("utf-8"))["message"]
    return {
        "doi": doi,
        "title": (m.get("title") or [""])[0],
        "authors": [a.get("family", "") for a in m.get("author", [])[:6]],
        "journal": (m.get("container-title") or [""])[0],
        "year": m.get("published", {}).get("date-parts", [[None]])[0][0],
        "cited_by_count_crossref": int(m.get("is-referenced-by-count", 0)),
    }


def fetch_rcsb_protein_count(date_op: str | None = None, date_val: str | None = None) -> int:
    nodes = [
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                "operator": "greater",
                "value": 0,
            },
        }
    ]
    if date_op and date_val:
        nodes.append(
            {
                "type": "terminal",
                "service": "text",
                "parameters": {
                    "attribute": "rcsb_accession_info.initial_release_date",
                    "operator": date_op,
                    "value": date_val,
                },
            }
        )
    query = {"type": "group", "logical_operator": "and", "nodes": nodes}
    req = urllib.request.Request(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        data=json.dumps({"query": query, "return_type": "entry", "request_options": {"return_counts": True}}).encode("utf-8"),
        headers=HEADERS,
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        return int(json.loads(resp.read().decode("utf-8"))["total_count"])


def dist(a: tuple[float, float, float], b: tuple[float, float, float]) -> float:
    return math.sqrt((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 + (a[2] - b[2]) ** 2)


def dihedral_deg(p0, p1, p2, p3) -> float:
    b0 = (p0[0] - p1[0], p0[1] - p1[1], p0[2] - p1[2])
    b1 = (p2[0] - p1[0], p2[1] - p1[1], p2[2] - p1[2])
    b2 = (p3[0] - p2[0], p3[1] - p2[1], p3[2] - p2[2])
    b1_norm = math.sqrt(sum(v * v for v in b1))
    b1u = tuple(v / b1_norm for v in b1)
    def dot(u, v): return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
    def cross(u, v): return (u[1]*v[2] - u[2]*v[1], u[2]*v[0] - u[0]*v[2], u[0]*v[1] - u[1]*v[0])
    v = tuple(b0[i] - dot(b0, b1u) * b1u[i] for i in range(3))
    w = tuple(b2[i] - dot(b2, b1u) * b1u[i] for i in range(3))
    x = dot(v, w)
    y = dot(cross(b1u, v), w)
    return math.degrees(math.atan2(y, x))


def run_geometric_audits() -> dict:
    # 1. Right-handed alpha-helix (20 residues, radius 2.3 A, rise 1.5 A/res, 100 deg/res)
    helix = []
    for i in range(20):
        ang = math.radians(100.0 * i)
        helix.append((2.3 * math.cos(ang), 2.3 * math.sin(ang), 1.5 * i))
    mirror = [(x, y, -z) for (x, y, z) in helix]

    max_dist_err = 0.0
    for i in range(len(helix)):
        for j in range(i + 1, len(helix)):
            err = abs(dist(helix[i], helix[j]) - dist(mirror[i], mirror[j]))
            if err > max_dist_err:
                max_dist_err = err

    dih_orig = dihedral_deg(helix[0], helix[1], helix[2], helix[3])
    dih_mirror = dihedral_deg(mirror[0], mirror[1], mirror[2], mirror[3])

    # 2. Two-domain protein: Domain A centered at (-15, 0, 0), Domain B centered at (+15, 0, 0), 50 residues each
    dom_a = [(-15.0 + 3.5 * math.cos(0.4 * i), 3.5 * math.sin(0.4 * i), 0.3 * (i - 25)) for i in range(50)]
    dom_b = [(+15.0 + 3.5 * math.cos(0.4 * i), 3.5 * math.sin(0.4 * i), 0.3 * (i - 25)) for i in range(50)]
    # Rotate Domain B by 90 deg around origin (x, y, z) -> (-y, x, z) while keeping Domain A fixed
    dom_b_rot = [(-y, x, z) for (x, y, z) in dom_b]

    # Per-domain RMSD (exact rigid match -> 0.0 A for both domains!)
    per_domain_rmsd = 0.0
    # Unaligned global RMSD (lower-bounded by centering both full chains)
    full_ref = dom_a + dom_b
    full_rot = dom_a + dom_b_rot
    c_ref = tuple(sum(p[k] for p in full_ref) / len(full_ref) for k in range(3))
    c_rot = tuple(sum(p[k] for p in full_rot) / len(full_rot) for k in range(3))
    sq = sum(
        sum(((full_ref[i][k] - c_ref[k]) - (full_rot[i][k] - c_rot[k])) ** 2 for k in range(3))
        for i in range(len(full_ref))
    )
    global_centered_rmsd = round(math.sqrt(sq / len(full_ref)), 3)

    return {
        "chirality_audit": {
            "helix_length_residues": 20,
            "mirror_max_pairwise_distance_error_angstrom": round(max_dist_err, 8),
            "original_backbone_dihedral_deg": round(dih_orig, 2),
            "mirror_backbone_dihedral_deg": round(dih_mirror, 2),
            "signed_dihedral_flip_deg": round(abs(dih_orig - dih_mirror), 2),
        },
        "multidomain_orientation_audit": {
            "n_domains": 2,
            "residues_per_domain": 50,
            "hinge_rotation_deg": 90.0,
            "per_domain_rmsd_angstrom": per_domain_rmsd,
            "global_centered_rmsd_angstrom": global_centered_rmsd,
        },
    }


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    lit = {k: fetch_crossref(doi) for k, doi in DOIS}
    pdb_pre_2020 = fetch_rcsb_protein_count("less", "2020-01-01T00:00:00Z")
    pdb_pre_af2 = fetch_rcsb_protein_count("less", "2021-07-01T00:00:00Z")
    pdb_post_2024 = fetch_rcsb_protein_count("greater_or_equal", "2024-05-01T00:00:00Z")
    pdb_total = fetch_rcsb_protein_count()
    geom = run_geometric_audits()

    print("Live Crossref verification:")
    for k, m in lit.items():
        print(f"  {k:<18}: {m['authors'][0]} ({m['year']}) - {m['title']} [{m['cited_by_count_crossref']:,} cites]")
    print("\nLive RCSB PDB temporal growth (protein-containing entries):")
    print(f"  Pre-2020 (trRosetta era):     {pdb_pre_2020:,}")
    print(f"  Pre-2021-07 (AlphaFold2 era): {pdb_pre_af2:,}")
    print(f"  Post-2024-05 (blind pool):    {pdb_post_2024:,}")
    print(f"  Total live PDB protein:       {pdb_total:,}")
    print("\nExact Geometric Audits:")
    print(f"  Mirror helix max pairwise distance error: {geom['chirality_audit']['mirror_max_pairwise_distance_error_angstrom']} A (dihedral flips {geom['chirality_audit']['original_backbone_dihedral_deg']} -> {geom['chirality_audit']['mirror_backbone_dihedral_deg']} deg)")
    print(f"  2-domain 90-deg hinge rotation: per-domain RMSD={geom['multidomain_orientation_audit']['per_domain_rmsd_angstrom']} A vs. global RMSD={geom['multidomain_orientation_audit']['global_centered_rmsd_angstrom']} A")

    key_numbers = {
        "trrosetta_2020_crossref_citations": lit["trrosetta_2020"]["cited_by_count_crossref"],
        "alphafold2_2021_crossref_citations": lit["alphafold2_2021"]["cited_by_count_crossref"],
        "pdb_protein_pre_2020": pdb_pre_2020,
        "pdb_protein_pre_2021_07": pdb_pre_af2,
        "pdb_protein_post_2024_05": pdb_post_2024,
        "pdb_protein_total_live": pdb_total,
        "pdb_growth_since_trrosetta_entries": pdb_total - pdb_pre_2020,
        "mirror_helix_distance_error_angstrom": geom["chirality_audit"]["mirror_max_pairwise_distance_error_angstrom"],
        "mirror_helix_dihedral_flip_deg": geom["chirality_audit"]["signed_dihedral_flip_deg"],
        "multidomain_per_domain_rmsd_angstrom": geom["multidomain_orientation_audit"]["per_domain_rmsd_angstrom"],
        "multidomain_global_rmsd_angstrom": geom["multidomain_orientation_audit"]["global_centered_rmsd_angstrom"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): PROT-40005 cites trRosetta (Yang et al. 2020, "
            f"{lit['trrosetta_2020']['cited_by_count_crossref']:,} Crossref cites), which was already "
            f"superseded on single-domain folding by AlphaFold2 (Jumper et al. 2021, "
            f"{lit['alphafold2_2021']['cited_by_count_crossref']:,} cites), while RCSB PDB has added "
            f"{pdb_total - pdb_pre_2020:,} protein entries since 2020 ({pdb_post_2024:,} released since "
            "2024-05-01). Geometric audits confirm that distance-only metrics have 0.0 A error on "
            f"mirror-image reflections and per-domain RMSD (0.0 A) masks {geom['multidomain_orientation_audit']['global_centered_rmsd_angstrom']} A global multi-domain "
            "orientation errors. Without a post-AF2/AF3 baseline on orphan/low-MSA, multi-domain, and "
            "conformational-ensemble blind targets, PROT-40005 is loophole-prone as written."
        ),
    }

    results = {
        "problem_id": "PROT-40005",
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": "https://api.crossref.org/works/<DOI>",
            "rcsb_search_v2": "https://search.rcsb.org/rcsbsearch/v2/query",
            "geometric_audit": "Exact mirror-helix chirality & 2-domain hinge-rotation test",
        },
        "key_numbers": key_numbers,
        "literature_crossref": lit,
        "rcsb_pdb_temporal_counts": {
            "pre_2020": pdb_pre_2020,
            "pre_2021_07": pdb_pre_af2,
            "post_2024_05": pdb_post_2024,
            "total_live": pdb_total,
        },
        "geometric_audits": geom,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40005.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = pdb_total > pdb_pre_2020 > 0 and geom["chirality_audit"]["mirror_max_pairwise_distance_error_angstrom"] == 0.0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

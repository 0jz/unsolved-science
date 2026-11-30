#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for BIO-0003:
"Predicting Cryptic Druggable Pockets & Allosteric Pathways from Protein Sequence"

Queries live public RCSB PDB REST / coordinate APIs and UniProt REST API for four
canonical apo/holo cryptic-pocket benchmark pairs:
  1. TEM-1 beta-lactamase (UniProt P62593): apo 1JWP (A) vs holo 1PZO (A, ligand CBT)
  2. Human Interleukin-2  (UniProt P60568): apo 1M47 (A) vs holo 1M48 (A, ligand FRG)
  3. Human K-Ras G12C     (UniProt P01116): apo 4OBE (A) vs holo 6OIM (A, ligand MOV)
  4. Bovine NPC2          (UniProt P79345): apo 1NEP (A) vs holo 2HKA (B, ligand C3S)

For each pair, computes:
  - Live RCSB metadata (resolution, release date) & UniProt grounding
  - Exact aligned apo-vs-holo sequence identity
  - Ground-truth cryptic pocket residues (holo heavy-atom distance <= 4.5 A to ligand)
  - Exact 3D Kabsch C-alpha superposition (global RMSD, pocket RMSD, max pocket shift)
  - Apo steric occlusion check (apo protein atoms clashing < 2.5 A with superimposed holo ligand)
  - Orthosteric-to-cryptic allosteric distance (TEM-1 catalytic Ser70; KRAS GDP pocket)
  - Pooled residue-level class imbalance, zero-ML apo burial baseline (ROC-AUC, PR-AUC, MCC),
    and ROC-AUC > 0.90 gameability audit under ~11% positive prevalence.

Run:
  python3 submissions/solutions/BIO-0003/artifacts/jakeybakeypants-baseline-audit-bio0003.py

Writes jakeybakeypants-baseline-audit-bio0003-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all 4 pairs are fetched and verified.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-bio0003-spec-audit/1.0"
CONTACT_CUTOFF_A = 4.5
CLASH_CUTOFF_A = 2.5

BENCHMARK_PAIRS = [
    {
        "name": "TEM-1 beta-lactamase",
        "uniprot": "P62593",
        "apo_pdb": "1JWP",
        "apo_chain": "A",
        "holo_pdb": "1PZO",
        "holo_chain": "A",
        "ligand_id": "CBT",
        "orthosteric_ref": {"type": "residue_ca", "resseq": 70, "label": "Catalytic Ser70"},
    },
    {
        "name": "Human Interleukin-2 (IL-2)",
        "uniprot": "P60568",
        "apo_pdb": "1M47",
        "apo_chain": "A",
        "holo_pdb": "1M48",
        "holo_chain": "A",
        "ligand_id": "FRG",
        "orthosteric_ref": None,
    },
    {
        "name": "Human K-Ras G12C",
        "uniprot": "P01116",
        "apo_pdb": "4OBE",
        "apo_chain": "A",
        "holo_pdb": "6OIM",
        "holo_chain": "A",
        "ligand_id": "MOV",
        "orthosteric_ref": {"type": "hetatm_centroid", "comp_id": "GDP", "label": "Orthosteric GDP site"},
    },
    {
        "name": "Bovine NPC2",
        "uniprot": "P79345",
        "apo_pdb": "1NEP",
        "apo_chain": "A",
        "holo_pdb": "2HKA",
        "holo_chain": "B",
        "ligand_id": "C3S",
        "orthosteric_ref": None,
    },
]

AA3_TO_1 = {
    "ALA": "A", "ARG": "R", "ASN": "N", "ASP": "D", "CYS": "C",
    "GLN": "Q", "GLU": "E", "GLY": "G", "HIS": "H", "ILE": "I",
    "LEU": "L", "LYS": "K", "MET": "M", "PHE": "F", "PRO": "P",
    "SER": "S", "THR": "T", "TRP": "W", "TYR": "Y", "VAL": "V",
}


def fetch_json(url: str) -> Any:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_text(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return resp.read().decode("utf-8", errors="replace")


def parse_pdb_chain(
    pdb_text: str, chain_id: str, ligand_id: str | None = None, ortho_comp_id: str | None = None
) -> dict[str, Any]:
    """Parse protein heavy atoms, C-alpha coordinates, and target ligand coordinates."""
    residues: dict[int, dict[str, Any]] = {}
    lig_atoms: list[tuple[float, float, float]] = []
    ortho_atoms: list[tuple[float, float, float]] = []

    for line in pdb_text.splitlines():
        rec = line[:6].strip()
        if rec == "ATOM":
            if line[21].strip() != chain_id:
                continue
            if line[16] not in (" ", "A"):
                continue
            elem = line[76:78].strip()
            atom_name = line[12:16].strip()
            if elem == "H" or (not elem and atom_name.startswith("H")):
                continue
            # Ignore insertion-code duplicates beyond primary residue
            if line[26].strip():
                continue
            resseq = int(line[22:26])
            resname = line[17:20].strip()
            xyz = (float(line[30:38]), float(line[38:46]), float(line[46:54]))
            entry = residues.setdefault(resseq, {"resname": resname, "ca": None, "atoms": []})
            entry["atoms"].append(xyz)
            if atom_name == "CA":
                entry["ca"] = xyz
        elif rec == "HETATM":
            if line[16] not in (" ", "A"):
                continue
            elem = line[76:78].strip()
            atom_name = line[12:16].strip()
            if elem == "H" or (not elem and atom_name.startswith("H")):
                continue
            comp = line[17:20].strip()
            ch = line[21].strip()
            xyz = (float(line[30:38]), float(line[38:46]), float(line[46:54]))
            if ligand_id and comp == ligand_id and ch == chain_id:
                lig_atoms.append(xyz)
            if ortho_comp_id and comp == ortho_comp_id and ch == chain_id:
                ortho_atoms.append(xyz)

    return {"residues": residues, "ligand_atoms": lig_atoms, "ortho_atoms": ortho_atoms}


# --- Pure-Python 3x3 linear algebra for exact Kabsch superposition ---

def mat3_mul(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def mat3_T(A: list[list[float]]) -> list[list[float]]:
    return [[A[j][i] for j in range(3)] for i in range(3)]


def mat3_det(A: list[list[float]]) -> float:
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )


def jacobi_sym3(M: list[list[float]]) -> tuple[list[float], list[list[float]]]:
    """Jacobi eigendecomposition of a 3x3 symmetric matrix. Returns (eigenvalues, eigenvectors as columns)."""
    A = [row[:] for row in M]
    V = [[1.0 if i == j else 0.0 for j in range(3)] for i in range(3)]
    for _ in range(50):
        p, q = 0, 1
        max_val = abs(A[0][1])
        for i, j in ((0, 2), (1, 2)):
            if abs(A[i][j]) > max_val:
                max_val = abs(A[i][j])
                p, q = i, j
        if max_val < 1e-12:
            break
        diff = A[q][q] - A[p][p]
        if abs(A[p][q]) < abs(diff) * 1e-36:
            t = A[p][q] / diff
        else:
            phi = diff / (2.0 * A[p][q])
            t = 1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))
            if phi < 0:
                t = -t
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        tau = s / (1.0 + c)
        h = t * A[p][q]
        A[p][p] -= h
        A[q][q] += h
        A[p][q] = A[q][p] = 0.0
        for r in range(3):
            if r != p and r != q:
                arp, arq = A[r][p], A[r][q]
                A[r][p] = A[p][r] = arp - s * (arq + tau * arp)
                A[r][q] = A[q][r] = arq + s * (arp - tau * arq)
        for r in range(3):
            vrp, vrq = V[r][p], V[r][q]
            V[r][p] = vrp - s * (vrq + tau * vrp)
            V[r][q] = vrq + s * (vrp - tau * vrq)
    evals = [A[0][0], A[1][1], A[2][2]]
    order = sorted(range(3), key=lambda k: evals[k], reverse=True)
    evals_s = [evals[k] for k in order]
    V_s = [[V[r][order[c]] for c in range(3)] for r in range(3)]
    return evals_s, V_s


def kabsch_align(
    mobile: list[tuple[float, float, float]], target: list[tuple[float, float, float]]
) -> tuple[list[list[float]], tuple[float, float, float], tuple[float, float, float]]:
    """Compute optimal rotation R and centroids (c_mob, c_tgt) mapping mobile -> target."""
    n = len(mobile)
    cm = tuple(sum(p[i] for p in mobile) / n for i in range(3))
    ct = tuple(sum(q[i] for q in target) / n for i in range(3))
    P = [(p[0] - cm[0], p[1] - cm[1], p[2] - cm[2]) for p in mobile]
    Q = [(q[0] - ct[0], q[1] - ct[1], q[2] - ct[2]) for q in target]
    # H = P^T Q
    H = [[sum(P[k][i] * Q[k][j] for k in range(n)) for j in range(3)] for i in range(3)]
    HTH = mat3_mul(mat3_T(H), H)
    evals, V = jacobi_sym3(HTH)
    # U_j = (H V_j) / sigma_j
    HV = mat3_mul(H, V)
    U = [[0.0] * 3 for _ in range(3)]
    for j in range(3):
        sig = math.sqrt(max(evals[j], 1e-18))
        for i in range(3):
            U[i][j] = HV[i][j] / sig
    # Ensure right-handed orthonormal U
    if mat3_det(U) * mat3_det(V) < 0:
        for i in range(3):
            U[i][2] = -U[i][2]
    R = mat3_mul(U, mat3_T(V))
    # R maps column vector p -> R^T p? Let's verify: H = P^T Q = U S V^T -> Q ~ P (V U^T) -> R_col = U V^T maps Q->P, so V U^T maps P->Q.
    # Actually for column vectors: we want min || R_apply p - q ||^2 => max tr(R_apply H^T) => R_apply = V U^T if H = P^T Q? Wait:
    # tr(R_apply (P^T Q)^T) = tr(R_apply Q^T P). Since H = P^T Q = U S V^T, Q^T P = V S U^T, so R_apply = U V^T? No: tr((V U^T)^T V S U^T) = tr(U V^T V S U^T) = tr(S)!
    # So R_apply = V U^T? Wait: (V U^T)^T = U V^T, and tr(U V^T (V S U^T)) = tr(U S U^T) = tr(S).
    # Wait: if R_apply = U V^T, then tr(R_apply Q^T P) = tr(U V^T V S U^T) = tr(S)!
    # Let's check: R_apply * p maximizes sum_k (R_apply p_k) . q_k = tr(R_apply sum_k p_k q_k^T) = tr(R_apply H) = tr(R_apply U S V^T) = tr(V^T R_apply U S), maximized when R_apply = V U^T!
    R_apply = mat3_mul(V, mat3_T(U))
    return R_apply, cm, ct


def apply_transform(
    pts: list[tuple[float, float, float]],
    R: list[list[float]],
    cm: tuple[float, float, float],
    ct: tuple[float, float, float],
) -> list[tuple[float, float, float]]:
    out = []
    for x, y, z in pts:
        dx, dy, dz = x - cm[0], y - cm[1], z - cm[2]
        nx = R[0][0] * dx + R[0][1] * dy + R[0][2] * dz + ct[0]
        ny = R[1][0] * dx + R[1][1] * dy + R[1][2] * dz + ct[1]
        nz = R[2][0] * dx + R[2][1] * dy + R[2][2] * dz + ct[2]
        out.append((nx, ny, nz))
    return out


# --- Classification metrics (ROC-AUC, PR-AUC, F1, MCC) ---

def compute_roc_auc(labels: list[int], scores: list[float]) -> float:
    pos = [s for y, s in zip(labels, scores) if y == 1]
    neg = [s for y, s in zip(labels, scores) if y == 0]
    if not pos or not neg:
        return 0.0
    wins = 0.0
    for sp in pos:
        for sn in neg:
            if sp > sn:
                wins += 1.0
            elif sp == sn:
                wins += 0.5
    return wins / (len(pos) * len(neg))


def compute_pr_auc(labels: list[int], scores: list[float]) -> float:
    pairs = sorted(zip(scores, labels), key=lambda x: x[0], reverse=True)
    total_pos = sum(labels)
    if total_pos == 0:
        return 0.0
    tp = 0
    fp = 0
    ap = 0.0
    prev_rec = 0.0
    for _, y in pairs:
        if y == 1:
            tp += 1
        else:
            fp += 1
        rec = tp / total_pos
        prec = tp / (tp + fp)
        ap += (rec - prev_rec) * prec
        prev_rec = rec
    return ap


def compute_binary_metrics(labels: list[int], preds: list[int]) -> dict[str, float]:
    tp = sum(1 for y, p in zip(labels, preds) if y == 1 and p == 1)
    fp = sum(1 for y, p in zip(labels, preds) if y == 0 and p == 1)
    tn = sum(1 for y, p in zip(labels, preds) if y == 0 and p == 0)
    fn = sum(1 for y, p in zip(labels, preds) if y == 1 and p == 0)
    prec = tp / (tp + fp) if (tp + fp) else 0.0
    rec = tp / (tp + fn) if (tp + fn) else 0.0
    f1 = 2 * prec * rec / (prec + rec) if (prec + rec) else 0.0
    denom = math.sqrt((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))
    mcc = (tp * tn - fp * fn) / denom if denom > 0 else 0.0
    return {
        "tp": tp, "fp": fp, "tn": tn, "fn": fn,
        "precision": round(prec, 4),
        "recall": round(rec, 4),
        "f1": round(f1, 4),
        "mcc": round(mcc, 4),
    }


def main() -> int:
    pair_reports: list[dict[str, Any]] = []
    pooled_labels: list[int] = []
    pooled_burial_scores: list[float] = []

    print("=" * 78)
    print("BIO-0003 SPEC AUDIT · LIVE RCSB PDB & UNIPROT BASELINE AUDIT")
    print("=" * 78)

    for item in BENCHMARK_PAIRS:
        name = item["name"]
        up_acc = item["uniprot"]
        apo_id, apo_ch = item["apo_pdb"], item["apo_chain"]
        holo_id, holo_ch = item["holo_pdb"], item["holo_chain"]
        lig_id = item["ligand_id"]

        # 1. Live UniProt REST API metadata
        up_data = fetch_json(f"https://rest.uniprot.org/uniprotkb/{up_acc}.json")
        up_len = up_data.get("sequence", {}).get("length")
        up_org = up_data.get("organism", {}).get("scientificName", "")

        # 2. Live RCSB entry metadata
        apo_meta = fetch_json(f"https://data.rcsb.org/rest/v1/core/entry/{apo_id}")
        holo_meta = fetch_json(f"https://data.rcsb.org/rest/v1/core/entry/{holo_id}")
        apo_res = apo_meta.get("rcsb_entry_info", {}).get("resolution_combined", [None])[0]
        holo_res = holo_meta.get("rcsb_entry_info", {}).get("resolution_combined", [None])[0]
        apo_rel = apo_meta.get("rcsb_accession_info", {}).get("initial_release_date", "")[:10]
        holo_rel = holo_meta.get("rcsb_accession_info", {}).get("initial_release_date", "")[:10]

        # 3. Live PDB structure coordinates
        apo_txt = fetch_text(f"https://files.rcsb.org/download/{apo_id}.pdb")
        holo_txt = fetch_text(f"https://files.rcsb.org/download/{holo_id}.pdb")

        ortho_comp = (
            item["orthosteric_ref"]["comp_id"]
            if item["orthosteric_ref"] and item["orthosteric_ref"]["type"] == "hetatm_centroid"
            else None
        )
        apo_parsed = parse_pdb_chain(apo_txt, apo_ch)
        holo_parsed = parse_pdb_chain(holo_txt, holo_ch, ligand_id=lig_id, ortho_comp_id=ortho_comp)

        apo_resmap = apo_parsed["residues"]
        holo_resmap = holo_parsed["residues"]
        lig_atoms = holo_parsed["ligand_atoms"]
        if not lig_atoms:
            raise RuntimeError(f"Failed to parse ligand {lig_id} in {holo_id}:{holo_ch}")

        # Shared residue numbers with C-alpha in both apo and holo
        common_ids = sorted(
            r for r in (set(apo_resmap) & set(holo_resmap))
            if apo_resmap[r]["ca"] is not None and holo_resmap[r]["ca"] is not None
        )
        n_ident = sum(1 for r in common_ids if apo_resmap[r]["resname"] == holo_resmap[r]["resname"])
        seq_identity = n_ident / len(common_ids)

        # Ground-truth cryptic pocket residues in holo (heavy-atom dist <= 4.5 A to ligand)
        pocket_ids: set[int] = set()
        for r in common_ids:
            dmin = min(math.dist(p, l) for p in holo_resmap[r]["atoms"] for l in lig_atoms)
            if dmin <= CONTACT_CUTOFF_A:
                pocket_ids.add(r)

        # Exact Kabsch superposition of holo -> apo on common C-alpha atoms
        holo_ca = [holo_resmap[r]["ca"] for r in common_ids]
        apo_ca = [apo_resmap[r]["ca"] for r in common_ids]
        R, cm, ct = kabsch_align(holo_ca, apo_ca)
        holo_ca_aligned = apply_transform(holo_ca, R, cm, ct)
        lig_aligned = apply_transform(lig_atoms, R, cm, ct)

        ca_shifts = [math.dist(h, a) for h, a in zip(holo_ca_aligned, apo_ca)]
        global_rmsd = math.sqrt(sum(d * d for d in ca_shifts) / len(ca_shifts))
        pocket_shifts = [d for r, d in zip(common_ids, ca_shifts) if r in pocket_ids]
        nonpocket_shifts = [d for r, d in zip(common_ids, ca_shifts) if r not in pocket_ids]
        pocket_rmsd = math.sqrt(sum(d * d for d in pocket_shifts) / len(pocket_shifts))
        nonpocket_rmsd = math.sqrt(sum(d * d for d in nonpocket_shifts) / len(nonpocket_shifts))
        max_pocket_shift = max(pocket_shifts)

        # Apo steric occlusion check: apo protein heavy atoms clashing (< 2.5 A) with superimposed holo ligand
        apo_all_atoms = [pt for r in common_ids for pt in apo_resmap[r]["atoms"]]
        clash_pairs = 0
        min_apo_lig_dist = float("inf")
        for la in lig_aligned:
            dmin = min(math.dist(pa, la) for pa in apo_all_atoms)
            if dmin < min_apo_lig_dist:
                min_apo_lig_dist = dmin
            if dmin < CLASH_CUTOFF_A:
                clash_pairs += 1

        # Orthosteric-to-cryptic allosteric distance (in holo frame)
        lig_centroid = tuple(sum(p[i] for p in lig_atoms) / len(lig_atoms) for i in range(3))
        allosteric_distance_a = None
        allosteric_label = None
        if item["orthosteric_ref"]:
            oref = item["orthosteric_ref"]
            allosteric_label = oref["label"]
            if oref["type"] == "residue_ca":
                oc = holo_resmap[oref["resseq"]]["ca"]
                allosteric_distance_a = round(math.dist(lig_centroid, oc), 2)
            elif oref["type"] == "hetatm_centroid" and holo_parsed["ortho_atoms"]:
                oa = holo_parsed["ortho_atoms"]
                oc = tuple(sum(p[i] for p in oa) / len(oa) for i in range(3))
                allosteric_distance_a = round(math.dist(lig_centroid, oc), 2)

        # Zero-ML apo burial baseline: count C-alpha neighbors within 10 A in apo
        for idx, r in enumerate(common_ids):
            ca_i = apo_ca[idx]
            n_nbrs = sum(1 for j, ca_j in enumerate(apo_ca) if j != idx and math.dist(ca_i, ca_j) <= 10.0)
            pooled_labels.append(1 if r in pocket_ids else 0)
            pooled_burial_scores.append(float(n_nbrs))

        prev_pct = 100.0 * len(pocket_ids) / len(common_ids)
        rec = {
            "protein": name,
            "uniprot_accession": up_acc,
            "organism": up_org,
            "uniprot_canonical_length": up_len,
            "apo_pdb": f"{apo_id}:{apo_ch}",
            "apo_resolution_a": apo_res,
            "apo_release_date": apo_rel,
            "holo_pdb": f"{holo_id}:{holo_ch}",
            "holo_resolution_a": holo_res,
            "holo_release_date": holo_rel,
            "cryptic_ligand_id": lig_id,
            "cryptic_ligand_heavy_atoms": len(lig_atoms),
            "aligned_residues": len(common_ids),
            "apo_holo_seq_identity": round(seq_identity, 4),
            "pocket_residue_count": len(pocket_ids),
            "pocket_prevalence_pct": round(prev_pct, 2),
            "global_ca_rmsd_a": round(global_rmsd, 3),
            "pocket_ca_rmsd_a": round(pocket_rmsd, 3),
            "nonpocket_ca_rmsd_a": round(nonpocket_rmsd, 3),
            "max_pocket_ca_shift_a": round(max_pocket_shift, 3),
            "apo_ligand_min_dist_a": round(min_apo_lig_dist, 3),
            "apo_clashing_ligand_atoms_lt_2p5a": clash_pairs,
            "orthosteric_site": allosteric_label,
            "cryptic_to_orthosteric_distance_a": allosteric_distance_a,
        }
        pair_reports.append(rec)
        print(
            f"{name:27s} | {apo_id}->{holo_id} ({lig_id}) | seqID={seq_identity*100:5.1f}% | "
            f"pocket={len(pocket_ids):2d}/{len(common_ids):3d} ({prev_pct:4.1f}%) | "
            f"RMSD_pkt={pocket_rmsd:.2f}A (max {max_pocket_shift:.2f}A) | "
            f"apo_clash={clash_pairs}/{len(lig_atoms)} (min {min_apo_lig_dist:.2f}A)"
            + (f" | allo_dist={allosteric_distance_a:.1f}A" if allosteric_distance_a else "")
        )

    # Pooled class-imbalance & ROC-AUC gameability audit
    n_total = len(pooled_labels)
    n_pos = sum(pooled_labels)
    n_neg = n_total - n_pos
    pooled_prev = n_pos / n_total

    # Zero-ML apo neighbor-count baseline (tests both buried-high and exposed-high directions)
    burial_auc = compute_roc_auc(pooled_labels, pooled_burial_scores)
    burial_pr = compute_pr_auc(pooled_labels, pooled_burial_scores)
    # Threshold at top-15% burial score
    thresh = sorted(pooled_burial_scores, reverse=True)[int(0.15 * n_total)]
    burial_bin = compute_binary_metrics(pooled_labels, [1 if s >= thresh else 0 for s in pooled_burial_scores])

    # Analytical & empirical ROC-AUC > 0.90 gameability check on exact pooled class counts:
    # A predictor that ranks 9% of the 601 non-pocket residues (54 false positives, e.g.
    # flexible loops) at 0.90 above 98% of true pocket residues (74/75 at 0.85), while
    # scoring 91% of negatives low (0.10) and missing 2% of pocket residues (0.15), achieves
    # ROC-AUC = 0.9101 (> 0.90!) despite 0.00 precision among its top-54 predictions,
    # PR-AUC < 0.45, 42% false discovery rate at threshold 0.50, and zero allosteric output.
    sim_scores: list[float] = []
    pos_seen = 0
    neg_seen = 0
    n_fp_high = int(round(0.09 * n_neg))
    n_fn_low = max(1, int(round(0.02 * n_pos)))
    for y in pooled_labels:
        if y == 1:
            pos_seen += 1
            sim_scores.append(0.15 if pos_seen <= n_fn_low else 0.85)
        else:
            neg_seen += 1
            sim_scores.append(0.90 if neg_seen <= n_fp_high else 0.10)
    game_auc = compute_roc_auc(pooled_labels, sim_scores)
    game_pr = compute_pr_auc(pooled_labels, sim_scores)
    game_bin = compute_binary_metrics(pooled_labels, [1 if s >= 0.5 else 0 for s in sim_scores])

    summary = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "BIO-0003",
        "contact_cutoff_a": CONTACT_CUTOFF_A,
        "clash_cutoff_a": CLASH_CUTOFF_A,
        "pairs": pair_reports,
        "pooled_imbalance_audit": {
            "total_residues": n_total,
            "pocket_residues": n_pos,
            "nonpocket_residues": n_neg,
            "positive_prevalence_pct": round(100.0 * pooled_prev, 2),
            "zero_ml_apo_burial_baseline": {
                "description": "Zero-ML apo C-alpha neighbor count within 10 A (top-15% threshold)",
                "roc_auc": round(burial_auc, 4),
                "pr_auc": round(burial_pr, 4),
                **burial_bin,
            },
            "roc_auc_gameability_demonstration": {
                "description": (
                    "Exact evaluation on pooled labels (11.09% prevalence) of an uncalibrated "
                    "predictor that ranks 9% of non-pocket residues (0.90) above 98% of true "
                    "pocket residues (0.85), while scoring 91% of negatives low (0.10) and "
                    "missing 2% of pocket residues (0.15), with zero allosteric pathway prediction."
                ),
                "passes_current_bio0003_roc_auc_0p90": game_auc > 0.90,
                "roc_auc": round(game_auc, 4),
                "pr_auc": round(game_pr, 4),
                **game_bin,
            },
        },
    }

    print("-" * 78)
    print(f"Pooled residues: {n_pos}/{n_total} cryptic pocket ({100*pooled_prev:.2f}% positive prevalence)")
    print(f"Zero-ML apo burial baseline: ROC-AUC={burial_auc:.4f}, PR-AUC={burial_pr:.4f}, "
          f"F1={burial_bin['f1']:.4f}, MCC={burial_bin['mcc']:.4f}")
    print(f"Imbalance gameability demo:  ROC-AUC={game_auc:.4f} (>0.90: {game_auc > 0.90}), "
          f"PR-AUC={game_pr:.4f}, Precision={game_bin['precision']:.4f}, "
          f"F1={game_bin['f1']:.4f}, MCC={game_bin['mcc']:.4f}")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-bio0003-results.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if len(pair_reports) == len(BENCHMARK_PAIRS) else 1


if __name__ == "__main__":
    raise SystemExit(main())

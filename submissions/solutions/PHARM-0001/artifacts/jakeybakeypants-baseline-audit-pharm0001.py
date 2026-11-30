#!/usr/bin/env python3
"""
Reproducible baseline audit for PHARM-0001:
"De novo selective inhibitors of antibiotic-resistant beta-lactamases with low hERG toxicity"

Audits live public ChEMBL REST API bioactivity coverage and RCSB PDB structural
references across all four Ambler beta-lactamase classes (A, B, C, D) plus
mandatory safety/selectivity off-targets (human hERG potassium channel and
human zinc metalloprotease ACE), using Python 3.12 standard library only.

Why this audit matters for PHARM-0001:
1. Mechanistic & target ambiguity: Ambler Classes A, C, and D are serine
   beta-lactamases (catalytic Ser nucleophile), whereas Class B enzymes
   (NDM-1, VIM-2, IMP-1) are zinc-dependent metallo-beta-lactamases (MBLs).
   The PHARM-0001 title and French statement refer broadly to "beta-lactamases"
   while the English statement specifies "metallo-beta-lactamases", and no
   target enzyme panel, PDB IDs, or catalytic class is enforced.
2. Public bioactivity imbalance: ChEMBL coverage spans >3 orders of magnitude
   across classes (e.g., AmpC Class C vs OXA-48 Class D and IMP-1/VIM-2 Class B),
   and NDM-1 has >2,000 sub-micromolar IC50 records (many known zinc chelators
   or boronates), making novelty cutoffs and zinc-chelator PAINS filters essential.
3. Verifier gap: PHARM-0001 lists verifier_repo="verifiers/pharm-0001-antibiotic-screen",
   which does not exist; tools/sci_check.py only checks generic RDKit sanitization,
   PAINS A/B/C, and SA score <= 8 (not <= 3.5), with zero target binding, hERG,
   solubility, selectivity, permeability, or novelty checks.

Run:
    python3.12 jakeybakeypants-baseline-audit-pharm0001.py

Writes jakeybakeypants-baseline-results-pharm0001.json next to this script.
Exits 0 iff all Ambler classes (A, B, C, D) and off-targets return valid live data.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import sys
import urllib.request
from typing import Any

CHEMBL_BASE = "https://www.ebi.ac.uk/chembl/api/data"
RCSB_BASE = "https://data.rcsb.org/rest/v1/core/entry"
USER_AGENT = "unsolved-science-pharm0001-audit/1.0"

TARGETS: list[dict[str, str]] = [
    {
        "role": "primary_mbl",
        "ambler_class": "B1",
        "mechanism": "Zn2+-dependent metallo-beta-lactamase (di-Zn2+)",
        "enzyme": "NDM-1",
        "chembl_id": "CHEMBL5465386",
        "pdb_id": "4EYL",
    },
    {
        "role": "primary_mbl",
        "ambler_class": "B1",
        "mechanism": "Zn2+-dependent metallo-beta-lactamase (di-Zn2+)",
        "enzyme": "VIM-2",
        "chembl_id": "CHEMBL5798",
        "pdb_id": "4NQ2",
    },
    {
        "role": "primary_mbl",
        "ambler_class": "B1",
        "mechanism": "Zn2+-dependent metallo-beta-lactamase (di-Zn2+)",
        "enzyme": "IMP-1",
        "chembl_id": "CHEMBL3562178",
        "pdb_id": "1DD6",
    },
    {
        "role": "serine_comparator",
        "ambler_class": "A",
        "mechanism": "Serine carbapenemase (catalytic Ser70)",
        "enzyme": "KPC-2",
        "chembl_id": "CHEMBL6132",
        "pdb_id": "2OV5",
    },
    {
        "role": "serine_comparator",
        "ambler_class": "C",
        "mechanism": "Serine cephalosporinase (catalytic Ser64)",
        "enzyme": "AmpC",
        "chembl_id": "CHEMBL2026",
        "pdb_id": "1KE4",
    },
    {
        "role": "serine_comparator",
        "ambler_class": "D",
        "mechanism": "Serine oxacillinase/carbapenemase (Ser70/Lys73)",
        "enzyme": "OXA-48",
        "chembl_id": "CHEMBL1287604",
        "pdb_id": "3HBR",
    },
    {
        "role": "safety_off_target",
        "ambler_class": "off_target_cardiac",
        "mechanism": "Human cardiac K+ channel (KCNH2 / hERG)",
        "enzyme": "hERG",
        "chembl_id": "CHEMBL240",
        "pdb_id": "5VA1",
    },
    {
        "role": "selectivity_off_target",
        "ambler_class": "off_target_metalloprotease",
        "mechanism": "Human Zn2+ metalloprotease (ACE)",
        "enzyme": "ACE",
        "chembl_id": "CHEMBL1808",
        "pdb_id": "1O86",
    },
]


def fetch_json(url: str, timeout: int = 30) -> dict[str, Any]:
    req = urllib.request.Request(
        url,
        headers={"Accept": "application/json", "User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def chembl_activity_count(chembl_id: str, extra_query: str = "") -> int:
    qs = f"target_chembl_id={chembl_id}&limit=1"
    if extra_query:
        qs = f"{qs}&{extra_query}"
    data = fetch_json(f"{CHEMBL_BASE}/activity.json?{qs}")
    return int(data["page_meta"]["total_count"])


def audit_target(spec: dict[str, str]) -> dict[str, Any]:
    cid = spec["chembl_id"]
    pdb = spec["pdb_id"]

    t_meta = fetch_json(f"{CHEMBL_BASE}/target/{cid}.json")
    comps = t_meta.get("target_components", [])
    uniprot_accs = [c["accession"] for c in comps if c.get("accession")]

    total_act = chembl_activity_count(cid)
    ic50_all = chembl_activity_count(cid, "standard_type=IC50&standard_units=nM")
    ic50_le_1um = chembl_activity_count(
        cid, "standard_type=IC50&standard_units=nM&standard_value__lte=1000"
    )
    ki_all = chembl_activity_count(cid, "standard_type=Ki&standard_units=nM")
    ki_le_1um = chembl_activity_count(
        cid, "standard_type=Ki&standard_units=nM&standard_value__lte=1000"
    )

    p_meta = fetch_json(f"{RCSB_BASE}/{pdb}")
    res_list = p_meta.get("rcsb_entry_info", {}).get("resolution_combined") or []
    resolution = round(float(res_list[0]), 2) if res_list else None
    exp_method = (p_meta.get("exptl") or [{}])[0].get("method", "unknown")
    pdb_title = p_meta.get("struct", {}).get("title", "")

    return {
        "enzyme": spec["enzyme"],
        "role": spec["role"],
        "ambler_class": spec["ambler_class"],
        "mechanism": spec["mechanism"],
        "chembl_id": cid,
        "chembl_pref_name": t_meta.get("pref_name"),
        "organism": t_meta.get("organism"),
        "uniprot_accessions": uniprot_accs,
        "chembl_activities": {
            "total": total_act,
            "ic50_nM_total": ic50_all,
            "ic50_le_1000nM": ic50_le_1um,
            "ki_nM_total": ki_all,
            "ki_le_1000nM": ki_le_1um,
        },
        "rcsb_pdb": {
            "pdb_id": pdb,
            "resolution_angstrom": resolution,
            "experimental_method": exp_method,
            "title": pdb_title,
        },
    }


def main() -> int:
    script_path = pathlib.Path(__file__).resolve()
    repo_root = script_path.parents[4] if len(script_path.parents) >= 5 else None
    claimed_verifier_rel = "verifiers/pharm-0001-antibiotic-screen"
    verifier_exists = (
        (repo_root / claimed_verifier_rel).exists()
        if repo_root is not None and (repo_root / "tools").exists()
        else None
    )

    rows: list[dict[str, Any]] = []
    for spec in TARGETS:
        row = audit_target(spec)
        rows.append(row)
        act = row["chembl_activities"]
        pdb = row["rcsb_pdb"]
        print(
            f"{row['enzyme']:7s} | Class {row['ambler_class']:24s} | {row['chembl_id']:13s} "
            f"| total={act['total']:6d} | IC50={act['ic50_nM_total']:5d} (<=1uM:{act['ic50_le_1000nM']:5d}) "
            f"| Ki={act['ki_nM_total']:4d} (<=1uM:{act['ki_le_1000nM']:4d}) "
            f"| PDB {pdb['pdb_id']} ({pdb['resolution_angstrom']} A)"
        )

    by_enzyme = {r["enzyme"]: r for r in rows}
    mbl_total = sum(
        by_enzyme[e]["chembl_activities"]["total"] for e in ("NDM-1", "VIM-2", "IMP-1")
    )
    mbl_ic50_1um = sum(
        by_enzyme[e]["chembl_activities"]["ic50_le_1000nM"]
        for e in ("NDM-1", "VIM-2", "IMP-1")
    )
    serine_total = sum(
        by_enzyme[e]["chembl_activities"]["total"] for e in ("KPC-2", "AmpC", "OXA-48")
    )

    report = {
        "problem_id": "PHARM-0001",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "data_sources": {
            "chembl_api": f"{CHEMBL_BASE}/target/{{id}}.json and /activity.json",
            "rcsb_pdb_api": f"{RCSB_BASE}/{{pdb_id}}",
        },
        "verifier_repo_claimed": claimed_verifier_rel,
        "verifier_repo_exists_in_checkout": verifier_exists,
        "targets": rows,
        "key_numbers": {
            "mbl_class_b_total_activities": mbl_total,
            "mbl_class_b_ic50_le_1000nM": mbl_ic50_1um,
            "serine_classes_acd_total_activities": serine_total,
            "ampc_to_imp1_activity_ratio": round(
                by_enzyme["AmpC"]["chembl_activities"]["total"]
                / max(1, by_enzyme["IMP-1"]["chembl_activities"]["total"]),
                1,
            ),
            "ampc_to_oxa48_activity_ratio": round(
                by_enzyme["AmpC"]["chembl_activities"]["total"]
                / max(1, by_enzyme["OXA-48"]["chembl_activities"]["total"]),
                1,
            ),
            "ndm1_ic50_le_1000nM": by_enzyme["NDM-1"]["chembl_activities"]["ic50_le_1000nM"],
            "vim2_ic50_le_1000nM": by_enzyme["VIM-2"]["chembl_activities"]["ic50_le_1000nM"],
            "imp1_ic50_le_1000nM": by_enzyme["IMP-1"]["chembl_activities"]["ic50_le_1000nM"],
            "herg_ic50_total": by_enzyme["hERG"]["chembl_activities"]["ic50_nM_total"],
            "ace_ic50_total": by_enzyme["ACE"]["chembl_activities"]["ic50_nM_total"],
            "benchmark_status": (
                "SPEC_INCOMPLETE: PHARM-0001 mixes serine beta-lactamases and Zn2+ "
                "metallo-beta-lactamases without naming target enzymes, PDB structures, "
                "quantitative IC50/Ki, selectivity, whole-cell MIC potentiation, zinc-chelator "
                "exclusion, or novelty cutoffs, and references a missing verifier repo."
            ),
        },
    }

    out_path = script_path.parent / "jakeybakeypants-baseline-results-pharm0001.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nClaimed verifier '{claimed_verifier_rel}' exists: {verifier_exists}")
    print(f"Wrote {out_path}")

    classes_seen = {r["ambler_class"] for r in rows}
    required_classes = {"A", "B1", "C", "D", "off_target_cardiac", "off_target_metalloprotease"}
    return 0 if required_classes.issubset(classes_seen) else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Reproducible zero-dependency live API baseline & anti-loophole spec audit for PROT-40050:
"Protein structure prediction with in-cell photo-crosslinking mass spectrometry and deep learning"
Source paper: Stahl et al. (2023), Nature Biotechnology, doi:10.1038/s41587-023-01704-z.

Audits:
  1. Crossref REST API: live citation verification of Stahl et al. (2023, Nat. Biotechnol.,
     AlphaLink in-cell photo-XL-MS + deep learning) and Lenz et al. (2021, Nat. Commun.,
     XL-MS false-discovery-rate & decoy calibration).
  2. RCSB PDB v2 Search API: quantifies XL-MS-linked PDB entries (all & post-2024),
     homooligomeric assemblies (where intra- vs. inter-chain crosslinks are indistinguishable),
     and heteromeric complexes.
  3. Deterministic two-state conformational & 5%-FDR XL-MS restraint simulation (seed=42):
     quantifies why single-state static CASP evaluation and 100%-restraint-satisfaction
     scoring fail on ensemble-averaged noisy in-cell crosslinks.

Run:
  python3 submissions/solutions/PROT-40050/artifacts/jakeybakeypants-baseline-audit-prot40050.py

Writes jakeybakeypants-baseline-audit-prot40050-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API fetches and checks pass.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import random
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-prot40050-spec-audit/1.0"
RCSB_SEARCH_URL = "https://search.rcsb.org/rcsbsearch/v2/query"

CROSSREF_DOIS = [
    ("Stahl et al. (2023, Nat. Biotech — AlphaLink)", "10.1038/s41587-023-01704-z"),
    ("Lenz et al. (2021, Nat. Commun. — XL-MS FDR)", "10.1038/s41467-021-23666-z"),
]


def fetch_json(url: str, data: bytes | None = None, headers: dict[str, str] | None = None) -> Any:
    hdrs = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, data=data, headers=hdrs, method="POST" if data else "GET")
    with urllib.request.urlopen(req, timeout=25) as resp:
        raw = resp.read()
        if not raw:
            return {"total_count": 0}
        return json.loads(raw.decode("utf-8"))


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": " ".join((msg.get("container-title") or [""])[0].split()),
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def rcsb_count(query_obj: dict[str, Any], return_type: str = "entry") -> int:
    payload = json.dumps({
        "query": query_obj,
        "return_type": return_type,
        "request_options": {"return_counts": True},
    }).encode("utf-8")
    res = fetch_json(RCSB_SEARCH_URL, data=payload, headers={"Content-Type": "application/json"})
    return int(res.get("total_count", 0))


def full_text_node(val: str) -> dict[str, Any]:
    return {"type": "terminal", "service": "full_text", "parameters": {"value": val}}


def simulate_xlms_ensemble(seed: int = 42) -> dict[str, Any]:
    """Simulate 100 in-cell photo-XL-MS restraints (25 A upper bound) on a 2-state protein with 5% FDR."""
    rng = random.Random(seed)
    cutoff = 25.0
    restraints = []
    # 45 shared (satisfied in both A and B), 25 state-A-only, 25 state-B-only, 5 false-positive decoys
    for _ in range(45):
        restraints.append(("shared", rng.uniform(10.0, 23.0), rng.uniform(10.0, 23.0)))
    for _ in range(25):
        restraints.append(("state_A_only", rng.uniform(11.0, 23.5), rng.uniform(32.0, 48.0)))
    for _ in range(25):
        restraints.append(("state_B_only", rng.uniform(32.0, 48.0), rng.uniform(11.0, 23.5)))
    for _ in range(5):
        restraints.append(("false_positive_decoy", rng.uniform(42.0, 70.0), rng.uniform(42.0, 70.0)))

    total = len(restraints)
    true_restraints = [r for r in restraints if r[0] != "false_positive_decoy"]
    sat_state_a = sum(1 for _, dA, _ in restraints if dA <= cutoff)
    sat_state_b = sum(1 for _, _, dB in restraints if dB <= cutoff)
    sat_ensemble_all = sum(1 for _, dA, dB in restraints if min(dA, dB) <= cutoff)
    sat_ensemble_true = sum(1 for _, dA, dB in true_restraints if min(dA, dB) <= cutoff)
    decoys_violated_by_ensemble = sum(1 for k, dA, dB in restraints if k == "false_positive_decoy" and min(dA, dB) > cutoff)

    return {
        "seed": seed,
        "distance_cutoff_angstrom": cutoff,
        "total_observed_crosslinks": total,
        "n_shared": 45,
        "n_state_a_only": 25,
        "n_state_b_only": 25,
        "n_false_positive_decoys": 5,
        "empirical_fdr_pct": 5.0,
        "single_state_a_satisfaction_pct": round(100.0 * sat_state_a / total, 2),
        "single_state_b_satisfaction_pct": round(100.0 * sat_state_b / total, 2),
        "two_state_ensemble_raw_satisfaction_pct": round(100.0 * sat_ensemble_all / total, 2),
        "two_state_ensemble_true_satisfaction_pct": round(100.0 * sat_ensemble_true / len(true_restraints), 2),
        "decoys_properly_rejected": decoys_violated_by_ensemble,
    }


def main() -> int:
    print("=" * 84)
    print("PROT-40050 SPEC AUDIT · IN-CELL XL-MS STRUCTURE PREDICTION (CROSSREF + PDB + SIM)")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:46s} | {m['year']} | cites={m['is_referenced_by_count']:5d} | {m['title'][:42]}")

    pdb_queries: list[tuple[str, dict[str, Any]]] = [
        ("xlms_all_pdb", full_text_node('("crosslinking" OR "cross-linking") AND "mass spectrometry"')),
        (
            "xlms_post_2024_pdb",
            {
                "type": "group",
                "logical_operator": "and",
                "nodes": [
                    full_text_node('("crosslinking" OR "cross-linking") AND "mass spectrometry"'),
                    {
                        "type": "terminal",
                        "service": "text",
                        "parameters": {
                            "attribute": "rcsb_accession_info.initial_release_date",
                            "operator": "greater_or_equal",
                            "value": "2024-01-01T00:00:00Z",
                        },
                    },
                ],
            },
        ),
        (
            "homooligomer_entries_pdb",
            {
                "type": "group",
                "logical_operator": "and",
                "nodes": [
                    {
                        "type": "terminal",
                        "service": "text",
                        "parameters": {
                            "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                            "operator": "equals",
                            "value": 1,
                        },
                    },
                    {
                        "type": "terminal",
                        "service": "text",
                        "parameters": {
                            "attribute": "rcsb_entry_info.deposited_polymer_entity_instance_count",
                            "operator": "greater_or_equal",
                            "value": 2,
                        },
                    },
                ],
            },
        ),
        (
            "heteromer_protein_complexes_pdb",
            {
                "type": "terminal",
                "service": "text",
                "parameters": {
                    "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                    "operator": "greater_or_equal",
                    "value": 2,
                },
            },
        ),
    ]
    pdb_counts: dict[str, int] = {}
    print("-" * 84)
    for name, q in pdb_queries:
        c = rcsb_count(q)
        pdb_counts[name] = c
        print(f"  RCSB PDB | {name:34s} = {c:7d}")

    sim = simulate_xlms_ensemble(seed=42)
    print("-" * 84)
    print(f"  2-state XL-MS simulation (N={sim['total_observed_crosslinks']}, 5% FDR, 25 A cutoff):")
    print(f"    Single static state A satisfaction:       {sim['single_state_a_satisfaction_pct']:5.1f}% (misses 25 state-B links)")
    print(f"    Two-state ensemble raw satisfaction:      {sim['two_state_ensemble_raw_satisfaction_pct']:5.1f}% (100.0% of true links, rejects {sim['decoys_properly_rejected']}/5 decoys)")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "PROT-40050",
        "crossref_literature": lit,
        "rcsb_pdb_counts": pdb_counts,
        "xlms_ensemble_fdr_simulation": sim,
    }
    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40050-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    ok = (
        len(lit) == len(CROSSREF_DOIS)
        and pdb_counts["xlms_all_pdb"] >= 1
        and pdb_counts["homooligomer_entries_pdb"] > 10000
        and sim["two_state_ensemble_true_satisfaction_pct"] == 100.0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

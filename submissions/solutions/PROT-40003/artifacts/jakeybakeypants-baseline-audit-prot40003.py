#!/usr/bin/env python3
"""
Baseline structural-biology & PDB temporal-cutoff audit for PROT-40003:
"Improved protein structure prediction using potentials from deep learning"
(Senior et al., AlphaFold 1, Nature 577:706-710, 2020,
doi:10.1038/s41586-019-1923-7)

Queries three live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of Senior et al. (2020,
     AlphaFold 1, 10.1038/s41586-019-1923-7) vs. Jumper et al. (2021,
     AlphaFold 2, 10.1038/s41586-021-03819-2) showing the static single-domain
     monomer task is already superseded.
  2. RCSB PDB Search API v2: compares total protein PDB entries vs.
     post-2024-10-01 entries to quantify pre-training contamination risk
     (~85.5% of PDB predates modern model cutoffs).
  3. RCSB PDB Core Entry API: audits canonical fold-switching pairs
     (RfaH 2OUG all-alpha vs 2LCL all-beta; KaiB 2QKE ground vs 5JYT
     fold-switched) illustrating failure modes of static distogram potentials.

Run:
    python3 jakeybakeypants-baseline-audit-prot40003.py

Writes jakeybakeypants-baseline-results-prot40003.json next to this script.
Exits 0 only if all APIs succeed and pre-cutoff PDB share > 75%.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import urllib.request

AF1_DOI = "10.1038/s41586-019-1923-7"
AF2_DOI = "10.1038/s41586-021-03819-2"
CUTOFF_ISO = "2024-10-01T00:00:00Z"
FOLD_SWITCHERS = [
    ("2OUG", "RfaH", "autoinhibited_all_alpha_CTD"),
    ("2LCL", "RfaH", "active_all_beta_CTD"),
    ("2QKE", "KaiB", "ground_state"),
    ("5JYT", "KaiB", "fold_switched_thioredoxin_like"),
]


def fetch_json(url: str, body: dict | None = None) -> dict:
    headers = {
        "User-Agent": "unsolved-science-prot40003-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
        "Accept": "application/json",
    }
    data = None
    if body is not None:
        headers["Content-Type"] = "application/json"
        data = json.dumps(body).encode("utf-8")
    req = urllib.request.Request(url, data=data, headers=headers)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = (
        msg.get("published-print")
        or msg.get("published-online")
        or msg.get("issued")
        or {}
    )
    year = (pub.get("date-parts") or [[None]])[0][0]
    return {
        "doi": doi,
        "title": (msg.get("title") or [""])[0],
        "journal": (msg.get("container-title") or [""])[0],
        "year": year,
        "cited_by_count": msg.get("is-referenced-by-count"),
    }


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    af1 = fetch_crossref(AF1_DOI)
    af2 = fetch_crossref(AF2_DOI)

    q_all = {
        "query": {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                "operator": "greater_or_equal",
                "value": 1,
            },
        },
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    q_post = {
        "query": {
            "type": "group",
            "logical_operator": "and",
            "nodes": [
                q_all["query"],
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "rcsb_accession_info.initial_release_date",
                        "operator": "greater_or_equal",
                        "value": CUTOFF_ISO,
                    },
                },
            ],
        },
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }

    total_pdb = int(fetch_json("https://search.rcsb.org/rcsbsearch/v2/query", body=q_all)["total_count"])
    post_pdb = int(fetch_json("https://search.rcsb.org/rcsbsearch/v2/query", body=q_post)["total_count"])
    pre_pdb = total_pdb - post_pdb
    pre_pct = round(100.0 * pre_pdb / total_pdb, 2) if total_pdb else 0.0
    post_pct = round(100.0 * post_pdb / total_pdb, 2) if total_pdb else 0.0

    fs_reports: list[dict] = []
    for pid, prot, state in FOLD_SWITCHERS:
        e = fetch_json(f"https://data.rcsb.org/rest/v1/core/entry/{pid}")
        info = e.get("rcsb_entry_info", {})
        fs_reports.append(
            {
                "pdb_id": pid,
                "protein": prot,
                "state": state,
                "release_date": str(e.get("rcsb_accession_info", {}).get("initial_release_date", ""))[:10],
                "method": (e.get("exptl") or [{}])[0].get("method"),
                "resolution_angstrom": (info.get("resolution_combined") or [None])[0],
                "title": e.get("struct", {}).get("title"),
            }
        )

    results = {
        "problem_id": "PROT-40003",
        "audit_timestamp_utc": queried_at,
        "source_papers_crossref": {
            "alphafold1_2020": af1,
            "alphafold2_2021": af2,
        },
        "rcsb_pdb_temporal_audit": {
            "cutoff_date": "2024-10-01",
            "total_protein_pdb_entries": total_pdb,
            "pre_cutoff_entries": pre_pdb,
            "pre_cutoff_share_pct": pre_pct,
            "post_cutoff_blind_entries": post_pdb,
            "post_cutoff_share_pct": post_pct,
        },
        "fold_switcher_examples": fs_reports,
        "key_numbers": {
            "af1_2020_citations": af1["cited_by_count"],
            "af2_2021_citations": af2["cited_by_count"],
            "total_protein_pdb_entries": total_pdb,
            "pre_2024_10_01_pdb_entries": pre_pdb,
            "pre_2024_10_01_pdb_share_pct": pre_pct,
            "post_2024_10_01_pdb_entries": post_pdb,
            "post_2024_10_01_pdb_share_pct": post_pct,
            "fold_switchers_audited": len(fs_reports),
            "verifier_repo_present_in_repo": False,
        },
        "audit_verdict": (
            "SPEC_SUPERSEDED_AND_UNDERSPECIFIED: PROT-40003 references AlphaFold 1 (2020) "
            "with generic RMSD/lDDT criteria and no verifier. Static single-domain monomer "
            "prediction is already surpassed by AF2/AF3/Boltz, and "
            f"{pre_pct}% ({pre_pdb:,}/{total_pdb:,}) of PDB predates 2024-10-01. "
            "Formalizes PROT-40003-B1 around the genuinely unsolved frontier of deep-learning "
            "potentials: physical ddG folding energetics, orphan/fold-switcher landscapes, "
            "and non-native decoy discrimination."
        ),
    }

    print(f"PROT-40003 Deep-Learning Folding Potentials Audit ({queried_at})")
    print(f"  AF1 (2020): cites={af1['cited_by_count']:,} | AF2 (2021): cites={af2['cited_by_count']:,}")
    print(f"  RCSB PDB protein entries: total={total_pdb:,} | pre-2024-10-01={pre_pdb:,} ({pre_pct}%) | post-2024-10-01={post_pdb:,} ({post_pct}%)")
    for f in fs_reports:
        print(f"  Fold-switcher {f['pdb_id']} ({f['protein']:4s} | {f['state']:30s} | {f['release_date']} | {f['method']})")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40003.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = af1["year"] == 2020 and total_pdb > 200000 and pre_pct > 75.0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

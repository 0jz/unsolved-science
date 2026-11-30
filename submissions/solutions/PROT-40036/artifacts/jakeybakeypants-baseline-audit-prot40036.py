#!/usr/bin/env python3
"""
Zero-dependency Python 3.12 live API + thermodynamic baseline audit for PROT-40036:
"Multistate and functional protein design using RoseTTAFold sequence space diffusion"
(Lisanza et al., Nature Biotechnology, 2024; DOI: 10.1038/s41587-024-02395-w)

Queries live public APIs:
  1. Crossref REST API: verifies primary paper (ProteinGenerator) and foundational
     structure-diffusion / inverse-folding baselines (RFdiffusion, ProteinMPNN).
  2. RCSB PDB v2 Search API: quantifies static X-ray dominance vs. solution NMR
     conformational ensembles, de novo designed entries, and multistate/allosteric
     entries—exposing the single-state CASP/PDB benchmark mismatch.
  3. Analytical two-state Boltzmann thermodynamics (RT = 0.5922 kcal/mol at 298 K):
     proves that single-state scRMSD/pLDDT is blind to the two-state free-energy gap
     (ddG) and effector-triggered population switching required for true multistate design.

Produces: jakeybakeypants-baseline-results-prot40036.json
"""

from __future__ import annotations

import json
import math
import sys
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (PROT-40036; mailto:audit@unsolved-science.org)"
TIMEOUT_SEC = 25
RT_298K_KCAL = 0.00198720425864083 * 298.15  # 0.59248 kcal/mol


def http_json(url: str, data: dict[str, Any] | None = None) -> dict[str, Any]:
    headers = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    body = None
    if data is not None:
        body = json.dumps(data).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=body, headers=headers)
    with urllib.request.urlopen(req, timeout=TIMEOUT_SEC) as resp:
        return json.loads(resp.read().decode("utf-8"))


def query_crossref(doi: str) -> dict[str, Any]:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
    payload = http_json(url)
    msg = payload["message"]
    title = (msg.get("title") or [""])[0]
    journal = (msg.get("container-title") or [""])[0]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])[:5]
    ]
    year = None
    for key in ("published-print", "published-online", "issued", "created"):
        parts = (msg.get(key) or {}).get("date-parts")
        if parts and parts[0]:
            year = parts[0][0]
            break
    return {
        "doi": doi,
        "title": title,
        "journal": journal,
        "year": year,
        "authors_first5": authors,
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
        "type": msg.get("type"),
    }


def query_rcsb_count(query_obj: dict[str, Any]) -> int:
    url = "https://search.rcsb.org/rcsbsearch/v2/query"
    payload = {
        "query": query_obj,
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    resp = http_json(url, data=payload)
    return int(resp.get("total_count", 0))


def boltzmann_two_state_audit() -> list[dict[str, Any]]:
    """
    Show that two states both passing scRMSD < 2.0 A can have radically different
    equilibrium occupancies depending on ddG = dG_B - dG_A at 298.15 K.
    """
    scenarios = [
        ("Balanced bistable switch (apo)", 0.0),
        ("Mild bias (90/10 resting state)", 1.30),
        ("Moderate bias (99/1 resting state)", 2.72),
        ("Kinetic/thermodynamic lock (false multistate)", 5.00),
        ("Deep single-state trap (false multistate)", 8.00),
    ]
    rows = []
    for label, ddg_kcal in scenarios:
        k_eq = math.exp(-ddg_kcal / RT_298K_KCAL)
        p_b = k_eq / (1.0 + k_eq)
        p_a = 1.0 - p_b
        rows.append(
            {
                "scenario": label,
                "ddG_B_minus_A_kcal_mol": ddg_kcal,
                "K_eq_B_over_A_298K": round(k_eq, 8),
                "state_A_occupancy_pct": round(100.0 * p_a, 5),
                "state_B_occupancy_pct": round(100.0 * p_b, 5),
                "detectable_by_single_state_scRMSD": False,
            }
        )
    return rows


def main() -> int:
    out_path = Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40036.json"

    crossref_dois = [
        ("primary_paper_proteingenerator", "10.1038/s41587-024-02395-w"),
        ("rfdiffusion_2023", "10.1038/s41586-023-06415-8"),
        ("proteinmpnn_2022", "10.1126/science.add2187"),
    ]
    literature: dict[str, Any] = {}
    for label, doi in crossref_dois:
        literature[label] = query_crossref(doi)
        time.sleep(0.2)

    rcsb_queries = {
        "total_pdb_entries": {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                "operator": "greater_or_equal",
                "value": 1,
            },
        },
        "xray_protein_entries": {
            "type": "group",
            "logical_operator": "and",
            "nodes": [
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                        "operator": "greater_or_equal",
                        "value": 1,
                    },
                },
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "exptl.method",
                        "operator": "exact_match",
                        "value": "X-RAY DIFFRACTION",
                    },
                },
            ],
        },
        "solution_nmr_protein_entries": {
            "type": "group",
            "logical_operator": "and",
            "nodes": [
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                        "operator": "greater_or_equal",
                        "value": 1,
                    },
                },
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "exptl.method",
                        "operator": "exact_match",
                        "value": "SOLUTION NMR",
                    },
                },
            ],
        },
        "cryoem_protein_entries": {
            "type": "group",
            "logical_operator": "and",
            "nodes": [
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                        "operator": "greater_or_equal",
                        "value": 1,
                    },
                },
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "exptl.method",
                        "operator": "exact_match",
                        "value": "ELECTRON MICROSCOPY",
                    },
                },
            ],
        },
        "de_novo_protein_entries": {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "struct_keywords.pdbx_keywords",
                "operator": "contains_phrase",
                "value": "DE NOVO PROTEIN",
            },
        },
        "primary_paper_deposited_pdb_entries": {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_primary_citation.pdbx_database_id_DOI",
                "operator": "exact_match",
                "value": "10.1038/s41587-024-02395-w",
            },
        },
    }

    rcsb_counts: dict[str, int] = {}
    for key, q in rcsb_queries.items():
        rcsb_counts[key] = query_rcsb_count(q)
        time.sleep(0.15)

    total = rcsb_counts["total_pdb_entries"]
    rcsb_summary = {
        **rcsb_counts,
        "xray_share_pct": round(100.0 * rcsb_counts["xray_protein_entries"] / total, 2),
        "solution_nmr_share_pct": round(100.0 * rcsb_counts["solution_nmr_protein_entries"] / total, 2),
        "cryoem_share_pct": round(100.0 * rcsb_counts["cryoem_protein_entries"] / total, 2),
        "de_novo_share_pct": round(100.0 * rcsb_counts["de_novo_protein_entries"] / total, 3),
    }

    thermo_rows = boltzmann_two_state_audit()

    result = {
        "problem_id": "PROT-40036",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version.split()[0],
        "literature_crossref": literature,
        "rcsb_pdb_structural_modality_audit": rcsb_summary,
        "boltzmann_two_state_gap_audit_298K": {
            "RT_kcal_mol": round(RT_298K_KCAL, 5),
            "scenarios": thermo_rows,
            "switching_requirement_note": (
                "Flipping state B occupancy from <=10% (apo) to >=90% (holo/triggered) "
                "requires a trigger-induced ddG shift of at least 2 * RT * ln(9) = 2.604 kcal/mol; "
                "single-state scRMSD/pLDDT checks neither the resting ddG balance nor the switching shift."
            ),
        },
        "key_loophole_findings": {
            "forward_folding_casp_mismatch": (
                "PROT-40036 is a generative sequence-space diffusion design paper (ProteinGenerator, "
                "Lisanza et al. Nat. Biotechnol. 2024), yet the problem card specifies a generic "
                "CASP/PDB/PED structure-prediction RMSD/lDDT criterion with placeholder verifier "
                "'verifiers/pending/prot-40036'."
            ),
            "static_xray_bias_in_pdb": (
                f"Of {total:,} protein-containing RCSB PDB entries, {rcsb_summary['xray_share_pct']}% "
                f"({rcsb_counts['xray_protein_entries']:,}) are static X-ray crystal structures, whereas "
                f"only {rcsb_summary['solution_nmr_share_pct']}% ({rcsb_counts['solution_nmr_protein_entries']:,}) "
                f"are solution NMR and only {rcsb_summary['de_novo_share_pct']}% ({rcsb_counts['de_novo_protein_entries']:,}) "
                f"are de novo designed proteins ({rcsb_counts['primary_paper_deposited_pdb_entries']} deposited under the primary DOI)."
            ),
            "scrmsd_blind_to_multistate_ddg": (
                "Self-consistency RMSD (scRMSD < 2.0 A) from single-state oracles (ESMFold/AF2) "
                "cannot distinguish a true bistable switch (|ddG| <= 1.3 kcal/mol, >=10% minor state) "
                "from a kinetically/thermodynamically trapped single-state fold (ddG = 5.0 kcal/mol -> 0.022% minor state)."
            ),
        },
    }

    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(rcsb_summary, indent=2))
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

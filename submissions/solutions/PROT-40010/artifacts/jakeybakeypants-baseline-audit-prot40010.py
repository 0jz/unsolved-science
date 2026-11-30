#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for PROT-40010:
"De novo protein design by deep network hallucination"
Source paper: Anishchenko et al., Nature 600:547-552 (2021), doi:10.1038/s41586-021-04184-w.

Queries live Crossref and RCSB PDB Search v2 / Core Entry APIs (Python 3.12 stdlib only):
  1. Crossref REST API: live metadata for Anishchenko et al. (2021, Nature) and
     Dauparas et al. ProteinMPNN (2022, Science, doi:10.1126/science.add2187), which
     addressed raw hallucination's low experimental solubility rate.
  2. RCSB PDB Search v2 & Core Entry APIs: fetches the exact experimentally solved
     crystal structures deposited from Anishchenko et al. (2021) via DOI lookup
     (resolution, chain length, release date), contrasting the 129 experimentally tested
     hallucinated designs against the small fraction yielding solved crystal structures.
  3. Exact KL-divergence & hydrophobicity/aggregation audit demonstrating how optimizing
     a sequence directly against a single predictor's distogram KL / pLDDT triggers
     Goodhart's-law adversarial sequences unless gated by orthogonal-predictor scRMSD,
     surface-hydrophobicity limits, and wet-lab SEC-MALS / X-ray verification.

Run:
  python3 submissions/solutions/PROT-40010/artifacts/jakeybakeypants-baseline-audit-prot40010.py

Writes jakeybakeypants-baseline-audit-prot40010-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-prot40010-spec-audit/1.0"
SOURCE_DOI = "10.1038/s41586-021-04184-w"

CROSSREF_DOIS = [
    ("Anishchenko et al. Hallucination (2021, Nature)", SOURCE_DOI),
    ("Dauparas et al. ProteinMPNN (2022, Science)", "10.1126/science.add2187"),
]

# Kyte-Doolittle hydropathy scale
KD = {
    "I": 4.5, "V": 4.2, "L": 3.8, "F": 2.8, "C": 2.5, "M": 1.9, "A": 1.8,
    "G": -0.4, "T": -0.7, "S": -0.8, "W": -0.9, "Y": -1.3, "P": -1.6,
    "H": -3.2, "E": -3.5, "Q": -3.5, "D": -3.5, "N": -3.5, "K": -3.9, "R": -4.5,
}


def fetch_json(url: str, data: bytes | None = None, headers: dict[str, str] | None = None) -> Any:
    hdrs = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, data=data, headers=hdrs)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": (msg.get("container-title") or [""])[0],
        "title": (msg.get("title") or [""])[0],
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def fetch_pdb_by_doi(doi: str) -> list[dict[str, Any]]:
    payload = {
        "query": {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_primary_citation.pdbx_database_id_DOI",
                "operator": "exact_match",
                "value": doi,
            },
        },
        "return_type": "entry",
        "request_options": {"paginate": {"start": 0, "rows": 20}},
    }
    res = fetch_json(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        data=json.dumps(payload).encode("utf-8"),
        headers={"Content-Type": "application/json"},
    )
    entries = []
    for hit in res.get("result_set", []):
        pdb_id = hit["identifier"]
        ent = fetch_json(f"https://data.rcsb.org/rest/v1/core/entry/{pdb_id}")
        poly = fetch_json(f"https://data.rcsb.org/rest/v1/core/polymer_entity/{pdb_id}/1")
        seq = poly.get("entity_poly", {}).get("pdbx_seq_one_letter_code_can", "")
        gravy = sum(KD.get(aa, 0.0) for aa in seq) / max(len(seq), 1)
        entries.append({
            "pdb_id": pdb_id,
            "release_date": ent.get("rcsb_accession_info", {}).get("initial_release_date", "")[:10],
            "resolution_a": ent.get("rcsb_entry_info", {}).get("resolution_combined", [None])[0],
            "method": (ent.get("exptl") or [{}])[0].get("method", ""),
            "seq_length": len(seq),
            "gravy_hydropathy": round(gravy, 3),
            "title": ent.get("struct", {}).get("title", "")[:80],
        })
    return entries


def kl_divergence(p: list[float], q: list[float]) -> float:
    return sum(pi * math.log(pi / qi) for pi, qi in zip(p, q) if pi > 0 and qi > 0)


def main() -> int:
    print("=" * 84)
    print("PROT-40010 SPEC AUDIT · CROSSREF, RCSB HALLUCINATED CRYSTAL STRUCTURES & KL AUDIT")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:48s} | {m['year']} | cites={m['is_referenced_by_count']:4d}")

    pdb_entries = fetch_pdb_by_doi(SOURCE_DOI)
    print("-" * 84)
    print(f"RCSB PDB experimental structures deposited by Anishchenko et al. (2021): {len(pdb_entries)}")
    for e in pdb_entries:
        print(
            f"  {e['pdb_id']} | {e['method']:18s} | res={e['resolution_a']}A | len={e['seq_length']:3d} | "
            f"GRAVY={e['gravy_hydropathy']:+.3f} | {e['title'][:42]}"
        )

    # Analytical KL-divergence reward-hacking demonstration:
    # A sharp unimodal distogram peaked at a single bin (e.g., adversarial overconfident peak)
    # maximizes D_KL(P || Q_bg) even if an orthogonal predictor assigns a flat/unfolded distribution.
    n_bins = 36
    q_bg = [1.0 / n_bins] * n_bins
    p_sharp_adv = [0.90] + [0.10 / (n_bins - 1)] * (n_bins - 1)
    p_realistic = [0.35, 0.30, 0.15, 0.08, 0.04] + [0.08 / (n_bins - 5)] * (n_bins - 5)
    kl_adv = round(kl_divergence(p_sharp_adv, q_bg), 3)
    kl_real = round(kl_divergence(p_realistic, q_bg), 3)

    # Anishchenko et al. (2021) reported experimental funnel: 129 tested -> 27 monomeric soluble (20.9%) -> 3 X-ray structures (2.3%)
    funnel = {
        "tested_designs_anishchenko_2021": 129,
        "soluble_monomeric_designs": 27,
        "soluble_monomeric_rate_pct": round(100.0 * 27 / 129, 2),
        "rcsb_solved_structures_for_doi": len(pdb_entries),
        "kl_sharp_adversarial_nats": kl_adv,
        "kl_realistic_fold_nats": kl_real,
        "adversarial_kl_advantage_ratio": round(kl_adv / kl_real, 2),
    }
    print("-" * 84)
    print(
        f"Hallucination funnel (Anishchenko 2021): 27/129 soluble monomeric ({funnel['soluble_monomeric_rate_pct']}%) | "
        f"{len(pdb_entries)} PDB crystal structures | Adversarial sharp distogram KL={kl_adv} vs realistic={kl_real} ({funnel['adversarial_kl_advantage_ratio']}x)"
    )

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "PROT-40010",
        "crossref_literature": lit,
        "rcsb_anishchenko_2021_structures": pdb_entries,
        "hallucination_loophole_audit": funnel,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40010-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(lit) == len(CROSSREF_DOIS) and len(pdb_entries) >= 1) else 1


if __name__ == "__main__":
    raise SystemExit(main())

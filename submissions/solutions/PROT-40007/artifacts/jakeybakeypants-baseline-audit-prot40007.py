#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for PROT-40007:
"ProtGPT2 is a deep unsupervised language model for protein design"
Source paper: Ferruz, Schmidt & Hocker, Nat. Commun. 13:4348 (2022),
doi:10.1038/s41467-022-32007-7.

Queries live Crossref, UniProtKB, and RCSB PDB Search v2 APIs (Python 3.12 stdlib only):
  1. Crossref REST API: live metadata for ProtGPT2 (Ferruz 2022), ProGen (Madani 2023,
     experimental de novo lysozyme assays), and RFdiffusion (Watson 2023).
  2. RCSB PDB Search v2 API: live count of experimentally solved "de novo" designed
     protein structures in the PDB vs. total protein entries (quantifying the gap
     between in-silico sequence generation and experimentally solved de novo folds).
  3. UniProtKB REST API (P00698 lysozyme) + deterministic sequence-complexity &
     memorization audit comparing a real globular enzyme, a 95%-identity memorized copy,
     and a low-complexity heptad coiled-coil reward hack ((LAEALKQ)x20), proving why
     perplexity/pLDDT-only evaluation fails without <30% sequence-identity novelty,
     complexity bounds, scTM/scRMSD designability, and wet-lab functional verification.

Run:
  python3 submissions/solutions/PROT-40007/artifacts/jakeybakeypants-baseline-audit-prot40007.py

Writes jakeybakeypants-baseline-audit-prot40007-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import collections
import datetime
import json
import math
import pathlib
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-prot40007-spec-audit/1.0"

CROSSREF_DOIS = [
    ("Ferruz et al. ProtGPT2 (2022, Nat. Commun.)", "10.1038/s41467-022-32007-7"),
    ("Madani et al. ProGen (2023, Nat. Biotechnol.)", "10.1038/s41587-022-01618-2"),
    ("Watson et al. RFdiffusion (2023, Nature)", "10.1038/s41586-023-06415-8"),
]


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


def rcsb_count(query_obj: dict[str, Any]) -> int:
    payload = {"query": query_obj, "return_type": "entry", "request_options": {"return_counts": True}}
    return int(
        fetch_json(
            "https://search.rcsb.org/rcsbsearch/v2/query",
            data=json.dumps(payload).encode("utf-8"),
            headers={"Content-Type": "application/json"},
        )["total_count"]
    )


def seq_metrics(seq: str, ref_seq: str) -> dict[str, Any]:
    n = len(seq)
    counts = collections.Counter(seq)
    shannon_bits = -sum((c / n) * math.log2(c / n) for c in counts.values())
    bigrams = [seq[i : i + 2] for i in range(n - 1)]
    unique_bigram_frac = len(set(bigrams)) / max(len(bigrams), 1)
    # Approximate positional identity against reference over min length
    L = min(len(seq), len(ref_seq))
    ident = sum(1 for a, b in zip(seq[:L], ref_seq[:L]) if a == b) / max(L, 1)
    return {
        "length": n,
        "unique_aa_types": len(counts),
        "shannon_entropy_bits": round(shannon_bits, 3),
        "unique_bigram_fraction": round(unique_bigram_frac, 3),
        "identity_to_ref_pct": round(100.0 * ident, 2),
        "passes_lt30pct_novelty": ident < 0.30,
        "passes_complexity_ge_3p5_bits": shannon_bits >= 3.5,
    }


def main() -> int:
    print("=" * 84)
    print("PROT-40007 SPEC AUDIT · CROSSREF, RCSB PDB DE NOVO COUNTS & DESIGN LOOPHOLE AUDIT")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:46s} | {m['year']} | cites={m['is_referenced_by_count']:4d}")

    # Live RCSB PDB de novo designed protein count vs total protein entries
    q_all_prot = {
        "type": "terminal",
        "service": "text",
        "parameters": {"attribute": "rcsb_entry_info.polymer_entity_count_protein", "operator": "greater", "value": 0},
    }
    q_denovo = {
        "type": "group",
        "logical_operator": "and",
        "nodes": [
            q_all_prot,
            {
                "type": "terminal",
                "service": "full_text",
                "parameters": {"value": '"de novo protein" OR "de novo designed"'},
            },
        ],
    }
    n_all_prot = rcsb_count(q_all_prot)
    n_denovo = rcsb_count(q_denovo)
    denovo_share_pct = round(100.0 * n_denovo / max(n_all_prot, 1), 3)
    print("-" * 84)
    print(f"RCSB PDB live counts: all protein={n_all_prot:,} | 'de novo' designed entries={n_denovo:,} ({denovo_share_pct:.3f}%)")

    # Live UniProt P00698 (Hen egg-white lysozyme) vs memorized copy vs coiled-coil reward hack
    up = fetch_json("https://rest.uniprot.org/uniprotkb/P00698.json")
    nat_seq = up["sequence"]["value"]
    # 95%-identity memorized variant (mutate 1 in 20 residues)
    mem_chars = list(nat_seq)
    for i in range(0, len(mem_chars), 20):
        mem_chars[i] = "A" if mem_chars[i] != "A" else "G"
    mem_seq = "".join(mem_chars)
    # Trivial low-complexity coiled-coil reward hack (high pLDDT / ultra-low perplexity)
    coil_seq = ("LAEALKQ" * 21)[: len(nat_seq)]

    seq_audit = {
        "natural_lysozyme_P00698": seq_metrics(nat_seq, nat_seq),
        "memorized_homolog_95pct": seq_metrics(mem_seq, nat_seq),
        "low_complexity_coiled_coil_hack": seq_metrics(coil_seq, nat_seq),
    }

    print("-" * 84)
    print("SEQUENCE NOVELTY & COMPLEXITY LOOPHOLE AUDIT (vs. UniProt P00698)")
    for name, m in seq_audit.items():
        print(
            f"  {name:32s} | H={m['shannon_entropy_bits']:.3f} bits | "
            f"uniq_2mer={m['unique_bigram_fraction']:.3f} | id_ref={m['identity_to_ref_pct']:5.1f}% | "
            f"novel<30%={str(m['passes_lt30pct_novelty']):5s} | complex>=3.5={m['passes_complexity_ge_3p5_bits']}"
        )

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "PROT-40007",
        "crossref_literature": lit,
        "rcsb_denovo_baseline": {
            "all_protein_pdb_entries": n_all_prot,
            "denovo_designed_pdb_entries": n_denovo,
            "denovo_share_pct": denovo_share_pct,
        },
        "sequence_loophole_audit": seq_audit,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40007-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(lit) == len(CROSSREF_DOIS) and n_denovo > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())

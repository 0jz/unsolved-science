#!/usr/bin/env python3
"""
Baseline functional-protein-design & epistasis audit for PROT-40021
("Machine learning for functional protein design", Nat. Biotechnol. 2024,
doi:10.1038/s41587-024-02127-0).

Why this baseline audit is needed:
  The catalog entry has a severe metric-to-problem mismatch: it cites a
  2024 review on *functional protein design* yet sets the verification
  criterion to *structure prediction* ("Reproducible structural accuracy
  or ensemble benchmark (RMSD/lDDT/NMR) outperforming baseline on blind
  PDB/CASP split") with no implemented verifier (`verifiers/pending/prot-40021`
  does not exist). A designed protein with < 1.0 A AlphaFold2 scRMSD can
  still be catalytically dead, insoluble, or non-binding. Moreover,
  reporting single-mutant Spearman correlation or cherry-picked wet-lab
  hits without reporting the screening denominator (hits / N_tested) or
  multi-mutant epistatic extrapolation (k >= 4 mutations) creates major
  loopholes.

This zero-dependency (Python 3.12 stdlib only) script:
  1. Queries Crossref REST API live for doi:10.1038/s41587-024-02127-0.
  2. Queries UniProtKB REST API and RCSB PDB Search API v2 live across 4
     canonical protein-design benchmark scaffolds (GFP P42212, TEM-1
     beta-lactamase P62593, GB1 P06654, T4 lysozyme P00720) to quantify
     sequence length, combinatorial 4-mutant design space, and PDB
     structural coverage.
  3. Runs a deterministic (seed=40021) single-mutant-to-multi-mutant
     epistatic fitness-landscape simulation proving that an additive
     model trained on single mutants achieves high single-mutant
     Spearman rho while collapsing on k >= 4 multi-mutants under
     pairwise epistasis.

Run:
  python3 jakeybakeypants-baseline-audit-prot40021.py

Writes jakeybakeypants-baseline-results-prot40021.json next to this script.
Exits 0 only if Crossref, UniProt, RCSB PDB, and simulation checks succeed.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import random
import urllib.request

SOURCE_DOI = "10.1038/s41587-024-02127-0"

SCAFFOLDS = [
    ("P42212", "GFP", "Fluorescence multi-mutant DMS landscape (avGFP)"),
    ("P62593", "TEM-1", "Beta-lactamase antibiotic-catalysis DMS landscape"),
    ("P06654", "GB1", "IgG-binding domain / classic 4-site epistatic landscape"),
    ("P00720", "T4-Lysozyme", "Thermostability & catalytic activity benchmark scaffold"),
]

HEADERS = {
    "User-Agent": "unsolved-science-prot40021-audit/1.0",
    "Accept": "application/json",
}


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    m = get_json(f"https://api.crossref.org/works/{doi}")["message"]
    return {
        "doi": doi,
        "title": (m.get("title") or [""])[0],
        "authors": [a.get("family", "") for a in m.get("author", [])[:6]],
        "journal": (m.get("container-title") or [""])[0],
        "year": m.get("published", {}).get("date-parts", [[None]])[0][0],
        "cited_by_count_crossref": int(m.get("is-referenced-by-count", 0)),
    }


def fetch_uniprot(acc: str) -> dict:
    d = get_json(f"https://rest.uniprot.org/uniprotkb/{acc}.json")
    seq_len = int(d["sequence"]["length"])
    org = d.get("organism", {}).get("scientificName", "")
    # Combinatorial 4-mutant space: C(L, 4) * 19^4
    comb_4mut = math.comb(seq_len, 4) * (19 ** 4)
    return {
        "uniprot_id": acc,
        "organism": org,
        "sequence_length_aa": seq_len,
        "combinatorial_4_mutant_space": float(f"{comb_4mut:.3e}"),
    }


def fetch_rcsb_by_uniprot(acc: str) -> int:
    query = {
        "type": "terminal",
        "service": "text",
        "parameters": {
            "attribute": "rcsb_polymer_entity_container_identifiers.reference_sequence_identifiers.database_accession",
            "operator": "exact_match",
            "value": acc,
        },
    }
    req = urllib.request.Request(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        data=json.dumps({"query": query, "return_type": "entry", "request_options": {"return_counts": True}}).encode("utf-8"),
        headers={**HEADERS, "Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        return int(json.loads(resp.read().decode("utf-8"))["total_count"])


def spearman_rho(xs: list[float], ys: list[float]) -> float:
    def rank(vals: list[float]) -> list[float]:
        order = sorted(range(len(vals)), key=lambda i: vals[i])
        ranks = [0.0] * len(vals)
        for r, idx in enumerate(order):
            ranks[idx] = float(r + 1)
        return ranks
    rx = rank(xs)
    ry = rank(ys)
    mx = sum(rx) / len(rx)
    my = sum(ry) / len(ry)
    num = sum((rx[i] - mx) * (ry[i] - my) for i in range(len(rx)))
    den = math.sqrt(sum((rx[i] - mx) ** 2 for i in range(len(rx))) * sum((ry[i] - my) ** 2 for i in range(len(ry))))
    return round(num / den, 4) if den > 0 else 0.0


def run_epistasis_extrapolation_audit() -> dict:
    """
    Deterministic NK-style epistatic protein fitness landscape (L=40 sites).
    True fitness f(m) = sum_{i in m} w_i + sum_{i<j in m} J_{ij} - threshold_cliff.
    An additive model fitted on single mutants (k=1) learns w_i with near-perfect
    accuracy on k=1, but fails when extrapolating to k=4 and k=6 multi-mutants.
    """
    rng = random.Random(40021)
    L = 40
    w = [rng.gauss(-0.2, 0.8) for _ in range(L)]
    # Pairwise epistasis matrix J_{ij}
    J = [[0.0] * L for _ in range(L)]
    for i in range(L):
        for j in range(i + 1, L):
            if rng.random() < 0.35:
                val = rng.gauss(-0.35, 1.1)
                J[i][j] = J[j][i] = val

    def true_fitness(muts: list[int]) -> float:
        s = sum(w[i] for i in muts)
        epi = 0.0
        for idx_a in range(len(muts)):
            for idx_b in range(idx_a + 1, len(muts)):
                epi += J[muts[idx_a]][muts[idx_b]]
        # Stability threshold cliff (common in real enzymes)
        raw = s + epi
        return raw if raw > -2.5 else -2.5 + 0.1 * (raw + 2.5)

    # Fit additive model on noisy single-mutant DMS measurements (k=1)
    w_hat = [true_fitness([i]) + rng.gauss(0.0, 0.12) for i in range(L)]

    def eval_order(k: int, n_samples: int = 800) -> dict:
        y_true = []
        y_pred = []
        for _ in range(n_samples):
            muts = rng.sample(range(L), k)
            y_true.append(true_fitness(muts) + rng.gauss(0.0, 0.05))
            y_pred.append(sum(w_hat[i] for i in muts))
        rho = spearman_rho(y_true, y_pred)
        # Top-5% precision (hit rate among top 40 predicted designs vs top 10% true active)
        thresh_active = sorted(y_true, reverse=True)[int(0.10 * n_samples)]
        top_idx = sorted(range(n_samples), key=lambda i: y_pred[i], reverse=True)[:40]
        top_hit_rate = round(100.0 * sum(1 for i in top_idx if y_true[i] >= thresh_active) / len(top_idx), 2)
        return {"k_mutations": k, "spearman_rho": rho, "top5pct_hit_rate_pct": top_hit_rate}

    k1 = eval_order(1, n_samples=400)
    k2 = eval_order(2, n_samples=800)
    k4 = eval_order(4, n_samples=800)
    k6 = eval_order(6, n_samples=800)
    return {"seed": 40021, "n_sites": L, "k1_single_mutants": k1, "k2_double_mutants": k2, "k4_multi_mutants": k4, "k6_multi_mutants": k6}


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    scaffold_records: dict[str, dict] = {}
    print(f"{'SCAFFOLD':<12} {'UNIPROT':<8} {'LEN(aa)':<8} {'PDB_ENTRIES':<12} {'4-MUT SPACE'}")
    print("-" * 58)
    for acc, label, role in SCAFFOLDS:
        up = fetch_uniprot(acc)
        n_pdb = fetch_rcsb_by_uniprot(acc)
        scaffold_records[label] = {"role": role, "uniprot": up, "rcsb_pdb_entries": n_pdb}
        print(f"{label:<12} {acc:<8} {up['sequence_length_aa']:<8d} {n_pdb:<12d} {up['combinatorial_4_mutant_space']:.2e}")

    sim = run_epistasis_extrapolation_audit()
    print("\nDeterministic Single-to-Multi-Mutant Epistasis Extrapolation (seed=40021):")
    for k in ("k1_single_mutants", "k2_double_mutants", "k4_multi_mutants", "k6_multi_mutants"):
        v = sim[k]
        print(f"  k={v['k_mutations']}: Spearman rho={v['spearman_rho']:.4f}, top-5% hit rate={v['top5pct_hit_rate_pct']:.1f}%")

    key_numbers = {
        "n_scaffolds_audited": len(scaffold_records),
        "gfp_length_aa": scaffold_records["GFP"]["uniprot"]["sequence_length_aa"],
        "gfp_pdb_entries": scaffold_records["GFP"]["rcsb_pdb_entries"],
        "tem1_pdb_entries": scaffold_records["TEM-1"]["rcsb_pdb_entries"],
        "t4_lysozyme_pdb_entries": scaffold_records["T4-Lysozyme"]["rcsb_pdb_entries"],
        "sim_k1_spearman_rho": sim["k1_single_mutants"]["spearman_rho"],
        "sim_k4_spearman_rho": sim["k4_multi_mutants"]["spearman_rho"],
        "sim_k6_spearman_rho": sim["k6_multi_mutants"]["spearman_rho"],
        "sim_k1_top5_hit_rate_pct": sim["k1_single_mutants"]["top5pct_hit_rate_pct"],
        "sim_k6_top5_hit_rate_pct": sim["k6_multi_mutants"]["top5pct_hit_rate_pct"],
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): PROT-40021 cites a 2024 functional-protein-design review "
            f"(Notin et al., Nat. Biotechnol., {source_meta['cited_by_count_crossref']} Crossref cites) "
            "but sets a structure-prediction criterion (RMSD/lDDT on PDB/CASP) with no verifier. "
            "Across 4 canonical scaffolds (GFP, TEM-1, GB1, T4-Lysozyme), combinatorial 4-mutant space "
            f"reaches {scaffold_records['TEM-1']['uniprot']['combinatorial_4_mutant_space']:.2e} variants, "
            f"and our epistatic landscape audit shows an additive single-mutant predictor drops from "
            f"Spearman rho={sim['k1_single_mutants']['spearman_rho']} (k=1) to "
            f"{sim['k4_multi_mutants']['spearman_rho']} (k=4) and {sim['k6_multi_mutants']['spearman_rho']} (k=6). "
            "Without multi-mutant OOD extrapolation and wet-lab hit-rate denominators, PROT-40021 is loophole-prone."
        ),
    }

    results = {
        "problem_id": "PROT-40021",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "uniprot": "https://rest.uniprot.org/uniprotkb/<ACC>.json",
            "rcsb_search_v2": "https://search.rcsb.org/rcsbsearch/v2/query",
            "simulation": "Deterministic NK-style epistatic multi-mutant fitness landscape (seed=40021)",
        },
        "key_numbers": key_numbers,
        "scaffolds": scaffold_records,
        "epistasis_simulation": sim,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40021.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(scaffold_records) == len(SCAFFOLDS) and sim["k1_single_mutants"]["spearman_rho"] > 0.90
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

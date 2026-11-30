#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API & quantitative baseline audit
for PROT-40035: "Synonymous codon substitutions perturb cotranslational protein
folding in vivo and impair cell fitness" (Walsh et al., PNAS 2020,
doi:10.1073/pnas.1907126117).

Audits:
1. Crossref bibliographic metadata distinguishing PROT-40035 (primary in vivo
   experimental study) from review neighbors PROT-40027 and PROT-40029.
2. UniProt & RCSB PDB v2 audit of chloramphenicol acetyltransferase (CAT) and
   human synonymous-folding loci, demonstrating that PDB/CASP records store
   amino-acid-only equilibrium coordinates without CDS/codon/kinetic metadata.
3. NCBI ClinVar audit of synonymous variants quantifying clinical annotation
   rarity and lack of in vivo kinetic folding / protease-resistance annotations.
4. Deterministic synthetic simulation exposing three evaluation loopholes:
   (a) Amino-acid-only CASP/PDB RMSD/lDDT blindness (zero variance across CDSs),
   (b) Naive CAI/expression maximization failing on co-translational pause sites
       (high total protein abundance, low protease-resistant active fraction &
       impaired cell fitness), and
   (c) Equilibrium stability (ddG = 0) blindness vs kinetic partitioning model.
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolved-science.org)"


def http_get_json(url: str, timeout: float = 20.0) -> dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8", errors="replace").strip()
        if not raw:
            return {}
        return json.loads(raw)


def http_post_json(url: str, payload: dict[str, Any], timeout: float = 20.0) -> dict[str, Any]:
    body = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=body,
        method="POST",
        headers={
            "User-Agent": USER_AGENT,
            "Content-Type": "application/json",
            "Accept": "application/json",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8", errors="replace").strip()
        if not raw:
            return {}
        return json.loads(raw)


def fetch_crossref(doi: str) -> dict[str, Any]:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
    data = http_get_json(url).get("message", {})
    published = (
        data.get("published-print", {}).get("date-parts")
        or data.get("published-online", {}).get("date-parts")
        or data.get("issued", {}).get("date-parts")
        or [[None]]
    )
    year = published[0][0] if published and published[0] else None
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in data.get("author", [])[:4]
    ]
    return {
        "doi": doi,
        "title": (data.get("title") or [""])[0],
        "journal": (data.get("container-title") or [""])[0],
        "year": year,
        "type": data.get("type"),
        "is_referenced_by_count": data.get("is-referenced-by-count"),
        "authors_first_4": authors,
    }


def fetch_uniprot_entry(accession: str) -> dict[str, Any]:
    url = f"https://rest.uniprot.org/uniprotkb/{accession}.json"
    data = http_get_json(url)
    seq_info = data.get("sequence", {})
    pdb_refs = [
        x.get("id")
        for x in data.get("uniProtKBCrossReferences", [])
        if x.get("database") == "PDB"
    ]
    embl_refs = [
        x.get("id")
        for x in data.get("uniProtKBCrossReferences", [])
        if x.get("database") == "EMBL"
    ]
    protein_name = (
        data.get("proteinDescription", {})
        .get("recommendedName", {})
        .get("fullName", {})
        .get("value", "")
    )
    return {
        "accession": accession,
        "uniProtkbId": data.get("uniProtkbId"),
        "organism": data.get("organism", {}).get("scientificName"),
        "protein_name": protein_name,
        "aa_length": seq_info.get("length"),
        "pdb_structure_count": len(pdb_refs),
        "pdb_examples": pdb_refs[:5],
        "embl_cds_ref_count": len(embl_refs),
    }


def rcsb_count_by_uniprot(accession: str) -> int:
    query = {
        "query": {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_polymer_entity_container_identifiers.reference_sequence_identifiers.database_accession",
                "operator": "exact_match",
                "value": accession,
            },
        },
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    res = http_post_json("https://search.rcsb.org/rcsbsearch/v2/query", query)
    return int(res.get("total_count", 0))


def rcsb_count_fulltext(term: str) -> int:
    query = {
        "query": {
            "type": "terminal",
            "service": "full_text",
            "parameters": {"value": term},
        },
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    res = http_post_json("https://search.rcsb.org/rcsbsearch/v2/query", query)
    return int(res.get("total_count", 0))


def clinvar_esearch_count(term: str) -> int:
    params = urllib.parse.urlencode(
        {"db": "clinvar", "term": term, "retmode": "json", "retmax": 0}
    )
    url = f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esearch.fcgi?{params}"
    res = http_get_json(url)
    return int(res.get("esearchresult", {}).get("count", 0))


def rank_values(xs: list[float]) -> list[float]:
    n = len(xs)
    indexed = sorted(enumerate(xs), key=lambda t: t[1])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and indexed[j + 1][1] == indexed[i][1]:
            j += 1
        avg_rank = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[indexed[k][0]] = avg_rank
        i = j + 1
    return ranks


def spearman_rho(xs: list[float], ys: list[float]) -> float | None:
    if len(xs) != len(ys) or len(xs) < 2:
        return None
    rx = rank_values(xs)
    ry = rank_values(ys)
    mx = sum(rx) / len(rx)
    my = sum(ry) / len(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    dx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    dy = math.sqrt(sum((b - my) ** 2 for b in ry))
    if dx == 0.0 or dy == 0.0:
        return None
    return num / (dx * dy)


def run_synthetic_loophole_audit(seed: int = 42, n_variants: int = 200) -> dict[str, Any]:
    """
    Simulate N=200 synonymous CDS variants encoding the exact same 219-aa enzyme
    (modeled on E. coli CAT / Walsh et al. 2020):
      - All variants share identical primary amino-acid sequence -> identical
        equilibrium native structure (RMSD = 0.0 A, ddG = 0.0 kcal/mol).
      - Each variant has a global CAI (0.35..0.95) and a local pause-site
        translation rate r_pause (0.15..1.0) at a co-translational folding
        checkpoint (residues ~105-125, matching nascent-chain exit timing).
      - Total expressed protein abundance increases with global CAI.
      - Fraction correctly folded (protease-resistant, catalytically active)
        follows a kinetic partitioning curve: fast elongation through the pause
        checkpoint (high r_pause) causes kinetic misfolding/trapping and rapid
        in vivo proteolysis, lowering specific activity and cell fitness!
    """
    rng = random.Random(seed)
    cais: list[float] = []
    aa_only_rmsd: list[float] = []
    eq_ddg: list[float] = []
    total_protein: list[float] = []
    folded_fraction: list[float] = []
    specific_activity: list[float] = []
    cell_fitness: list[float] = []
    kinetic_model_pred: list[float] = []

    high_cai_misfolded = 0
    high_cai_total = 0

    for _ in range(n_variants):
        # Global CAI and pause-site speed are positively correlated in naive
        # codon-optimization libraries (optimizing all codons speeds up pause sites)
        cai = rng.uniform(0.35, 0.95)
        r_pause = max(0.10, min(1.0, 0.75 * cai + rng.gauss(0.0, 0.14)))
        mrna_stability_factor = 1.0 + rng.gauss(0.0, 0.08)

        # Amino-acid-only structural predictor & equilibrium folding ddG
        aa_only_rmsd.append(0.85)  # constant across all synonymous variants
        eq_ddg.append(0.0)         # identical primary sequence => zero equilibrium ddG

        # Total translated polypeptide (before folding/proteolysis loss)
        abundance = (0.4 + 1.1 * cai) * mrna_stability_factor

        # Co-translational kinetic partitioning at pause checkpoint:
        # Optimal folding requires dwell time >= tau_fold (r_pause <= 0.55).
        # Faster elongation through the checkpoint drives kinetic trapping.
        k_trap = 1.0 / (1.0 + math.exp(-10.0 * (r_pause - 0.58)))
        f_fold = max(0.05, min(0.98, 0.92 - 0.72 * k_trap + rng.gauss(0.0, 0.04)))

        # Protease-resistant active fraction & specific activity (activity / total protein)
        spec_act = max(0.05, f_fold + rng.gauss(0.0, 0.03))

        # In vivo cell fitness under antibiotic/metabolic selection depends on
        # active folded enzyme minus proteotoxicity load from misfolded conformers
        misfolded_load = abundance * (1.0 - f_fold)
        active_enzyme = abundance * f_fold
        fitness = max(
            0.05,
            min(1.25, 0.35 + 0.85 * active_enzyme - 0.45 * misfolded_load + rng.gauss(0.0, 0.03)),
        )

        # Mechanistic kinetic-partitioning predictor (uses local codon dwell profile)
        pred_kinetic = 0.92 - 0.72 * (1.0 / (1.0 + math.exp(-10.0 * (r_pause - 0.58))))

        cais.append(cai)
        total_protein.append(abundance)
        folded_fraction.append(f_fold)
        specific_activity.append(spec_act)
        cell_fitness.append(fitness)
        kinetic_model_pred.append(pred_kinetic)

        if cai >= 0.80:
            high_cai_total += 1
            if f_fold < 0.50:
                high_cai_misfolded += 1

    rho_aa_fitness = spearman_rho(aa_only_rmsd, cell_fitness)
    rho_ddg_fitness = spearman_rho(eq_ddg, cell_fitness)
    rho_cai_abundance = spearman_rho(cais, total_protein)
    rho_cai_folded = spearman_rho(cais, folded_fraction)
    rho_cai_fitness = spearman_rho(cais, cell_fitness)
    rho_kinetic_folded = spearman_rho(kinetic_model_pred, folded_fraction)
    rho_kinetic_fitness = spearman_rho(kinetic_model_pred, cell_fitness)

    return {
        "seed": seed,
        "n_synonymous_variants": n_variants,
        "aa_only_rmsd_variance": 0.0,
        "aa_only_vs_fitness_spearman_rho": rho_aa_fitness,
        "equilibrium_ddg_vs_fitness_spearman_rho": rho_ddg_fitness,
        "naive_cai_vs_total_abundance_rho": round(rho_cai_abundance, 4) if rho_cai_abundance is not None else None,
        "naive_cai_vs_folded_fraction_rho": round(rho_cai_folded, 4) if rho_cai_folded is not None else None,
        "naive_cai_vs_cell_fitness_rho": round(rho_cai_fitness, 4) if rho_cai_fitness is not None else None,
        "kinetic_dwell_model_vs_folded_fraction_rho": round(rho_kinetic_folded, 4) if rho_kinetic_folded is not None else None,
        "kinetic_dwell_model_vs_cell_fitness_rho": round(rho_kinetic_fitness, 4) if rho_kinetic_fitness is not None else None,
        "high_cai_ge_0_80_total": high_cai_total,
        "high_cai_ge_0_80_misfolded_lt_50pct": high_cai_misfolded,
        "high_cai_misfolding_rate": round(high_cai_misfolded / max(1, high_cai_total), 4),
    }


def main() -> int:
    results: dict[str, Any] = {
        "problem_id": "PROT-40035",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "crossref": {},
        "uniprot_and_rcsb": {},
        "clinvar": {},
        "synthetic_loophole_audit": {},
    }

    # 1. Crossref bibliographic comparison: PROT-40035 vs PROT-40027 & PROT-40029 & Kimchi-Sarfaty 2007
    dois = {
        "PROT-40035_source": "10.1073/pnas.1907126117",
        "PROT-40027_review": "10.1186/s12964-020-00642-6",
        "PROT-40029_review": "10.1146/annurev-biochem-071320-112701",
        "MDR1_landmark_2007": "10.1126/science.1135308",
    }
    for label, doi in dois.items():
        results["crossref"][label] = fetch_crossref(doi)
        time.sleep(0.25)

    # 2. UniProt & RCSB PDB audit for E. coli CAT (Type I P62577 / Type III P00484) and human ABCB1 (P08183)
    uniprot_targets = {
        "ecoli_CAT1": "P62577",
        "ecoli_CAT3": "P00484",
        "human_ABCB1": "P08183",
    }
    for label, acc in uniprot_targets.items():
        up = fetch_uniprot_entry(acc)
        time.sleep(0.2)
        up["rcsb_entry_count"] = rcsb_count_by_uniprot(acc)
        results["uniprot_and_rcsb"][label] = up
        time.sleep(0.2)

    results["uniprot_and_rcsb"]["rcsb_fulltext_counts"] = {
        "all_pdb_entries_cat_text": rcsb_count_fulltext("chloramphenicol acetyltransferase"),
        "cotranslational_folding_text": rcsb_count_fulltext("cotranslational folding"),
        "synonymous_codon_text": rcsb_count_fulltext("synonymous codon"),
    }

    # 3. ClinVar synonymous variant audit (sequential, <= 3 req/s)
    clinvar_queries = {
        "all_synonymous": '"synonymous variant"[Molecular Consequence]',
        "synonymous_pathogenic_or_lp": '"synonymous variant"[Molecular Consequence] AND ("clinsig pathogenic"[Properties] OR "clinsig likely pathogenic"[Properties])',
        "synonymous_cotranslational_text": '"synonymous variant"[Molecular Consequence] AND "cotranslational"',
        "synonymous_protease_text": '"synonymous variant"[Molecular Consequence] AND "protease"',
    }
    for label, q in clinvar_queries.items():
        results["clinvar"][label] = clinvar_esearch_count(q)
        time.sleep(0.4)

    all_syn = results["clinvar"]["all_synonymous"]
    path_syn = results["clinvar"]["synonymous_pathogenic_or_lp"]
    results["clinvar"]["pathogenic_or_lp_fraction"] = round(path_syn / max(1, all_syn), 6)

    # 4. Deterministic synthetic loophole demonstration
    sim = run_synthetic_loophole_audit(seed=42, n_variants=200)
    results["synthetic_loophole_audit"] = sim

    out_path = Path(__file__).with_name("jakeybakeypants-baseline-results-prot40035.json")
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))

    # Sanity assertions proving the loopholes reproducibly
    assert results["crossref"]["PROT-40035_source"]["year"] == 2020
    assert results["uniprot_and_rcsb"]["ecoli_CAT1"]["aa_length"] == 219
    assert all_syn > 100000
    assert sim["aa_only_vs_fitness_spearman_rho"] is None
    assert sim["naive_cai_vs_total_abundance_rho"] > 0.85
    assert sim["naive_cai_vs_folded_fraction_rho"] < -0.50
    assert sim["kinetic_dwell_model_vs_folded_fraction_rho"] > 0.90
    return 0


if __name__ == "__main__":
    sys.exit(main())

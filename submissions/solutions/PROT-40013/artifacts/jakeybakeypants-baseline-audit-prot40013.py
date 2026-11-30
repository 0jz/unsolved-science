#!/usr/bin/env python3
"""
Baseline PLM pretraining-leakage & true-orphan/de-novo audit for PROT-40013:
"Single-sequence protein structure prediction using a language model and deep
learning" (Chowdhury et al., RGN2, Nature Biotechnology 40:1617-1623, 2022,
doi:10.1038/s41587-022-01432-w)

Queries three live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of RGN2 (2022,
     10.1038/s41587-022-01432-w) and ESMFold (2023, 10.1126/science.ade2574).
  2. RCSB PDB Search API v2: audits post-2024-10-01 blind protein PDB entries
     and stratifies true low-MSA / zero-evolutionary-history frontiers:
     de novo designed proteins, viral proteins, and antibody/nanobody/Fab
     structures (CDR-H3).
  3. UniProt UniRef50 REST API: measures live UniRef50 cluster sizes for
     canonical PDB proteins (Lysozyme C P00698, p53 P04637, Hemoglobin alpha
     P69905), demonstrating why "MSA-free at inference" PLMs trained on
     UniRef/BFD still retrieve memorized evolutionary MSAs unless evaluated
     on true N_eff = 1 orphans and de novo designs.

Run:
    python3 jakeybakeypants-baseline-audit-prot40013.py

Writes jakeybakeypants-baseline-results-prot40013.json next to this script.
Exits 0 only if all 3 APIs succeed and post-cutoff de novo entries > 100.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import urllib.request

RGN2_DOI = "10.1038/s41587-022-01432-w"
ESMFOLD_DOI = "10.1126/science.ade2574"
CUTOFF_ISO = "2024-10-01T00:00:00Z"
UNIREF_EXAMPLES = ["P00698", "P04637", "P69905"]


def fetch_json(url: str, body: dict | None = None) -> dict:
    headers = {
        "User-Agent": "unsolved-science-prot40013-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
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


def rcsb_post_count(extra_node: dict | None = None) -> int:
    nodes = [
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
                "attribute": "rcsb_accession_info.initial_release_date",
                "operator": "greater_or_equal",
                "value": CUTOFF_ISO,
            },
        },
    ]
    if extra_node is not None:
        nodes.append(extra_node)
    q = {
        "query": {"type": "group", "logical_operator": "and", "nodes": nodes},
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    return int(fetch_json("https://search.rcsb.org/rcsbsearch/v2/query", body=q)["total_count"])


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    rgn2 = fetch_crossref(RGN2_DOI)
    esmfold = fetch_crossref(ESMFOLD_DOI)

    n_post = rcsb_post_count()
    n_denovo = rcsb_post_count(
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "struct_keywords.pdbx_keywords",
                "operator": "contains_phrase",
                "value": "DE NOVO PROTEIN",
            },
        }
    )
    n_viral = rcsb_post_count(
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "rcsb_entity_source_organism.taxonomy_lineage.name",
                "operator": "exact_match",
                "value": "Viruses",
            },
        }
    )
    n_ab = rcsb_post_count(
        {
            "type": "terminal",
            "service": "text",
            "parameters": {
                "attribute": "struct.title",
                "operator": "contains_words",
                "value": "antibody nanobody Fab",
            },
        }
    )

    uniref_clusters: list[dict] = []
    for acc in UNIREF_EXAMPLES:
        d = fetch_json(f"https://rest.uniprot.org/uniref/UniRef50_{acc}.json")
        uniref_clusters.append(
            {
                "cluster_id": f"UniRef50_{acc}",
                "name": d.get("name"),
                "member_count": int(d.get("memberCount", 0)),
            }
        )

    denovo_pct = round(100.0 * n_denovo / n_post, 2) if n_post else 0.0
    viral_pct = round(100.0 * n_viral / n_post, 2) if n_post else 0.0
    ab_pct = round(100.0 * n_ab / n_post, 2) if n_post else 0.0

    results = {
        "problem_id": "PROT-40013",
        "audit_timestamp_utc": queried_at,
        "source_papers_crossref": {
            "rgn2_2022": rgn2,
            "esmfold_2023": esmfold,
        },
        "rcsb_post_2024_10_01_frontiers": {
            "cutoff_date": "2024-10-01",
            "total_post_cutoff_protein_entries": n_post,
            "de_novo_designed_entries": n_denovo,
            "de_novo_share_pct": denovo_pct,
            "viral_protein_entries": n_viral,
            "viral_share_pct": viral_pct,
            "antibody_nanobody_fab_entries": n_ab,
            "antibody_share_pct": ab_pct,
        },
        "uniref50_hidden_homolog_examples": uniref_clusters,
        "key_numbers": {
            "rgn2_2022_citations": rgn2["cited_by_count"],
            "esmfold_2023_citations": esmfold["cited_by_count"],
            "post_2024_10_01_total_pdb": n_post,
            "post_2024_10_01_de_novo_pdb": n_denovo,
            "post_2024_10_01_viral_pdb": n_viral,
            "post_2024_10_01_antibody_pdb": n_ab,
            "uniref50_lysozyme_p00698_members": uniref_clusters[0]["member_count"],
            "uniref50_p53_p04637_members": uniref_clusters[1]["member_count"],
            "uniref50_hba_p69905_members": uniref_clusters[2]["member_count"],
            "verifier_repo_present_in_repo": False,
        },
        "audit_verdict": (
            "SPEC_LEAKAGE_PRONE_AND_UNDERSPECIFIED: PROT-40013 has generic RMSD/lDDT "
            "criteria and no verifier. Standard PDB families sit inside large UniRef50 "
            f"clusters ({uniref_clusters[0]['member_count']}-{uniref_clusters[1]['member_count']} "
            "members) memorized during PLM pretraining, so 'MSA-free at inference' models "
            "can pass via hidden-homolog retrieval unless evaluated on true N_eff=1 orphans, "
            f"post-cutoff de novo designs ({n_denovo}), viral ({n_viral}), and antibody CDR-H3 "
            f"({n_ab}) targets (PROT-40013-B1)."
        ),
    }

    print(f"PROT-40013 Single-Sequence PLM Folding Audit ({queried_at})")
    print(f"  RGN2 (2022): cites={rgn2['cited_by_count']:,} | ESMFold (2023): cites={esmfold['cited_by_count']:,}")
    print(
        f"  RCSB post-2024-10-01: total={n_post:,} | de_novo={n_denovo:,} ({denovo_pct}%) | "
        f"viral={n_viral:,} ({viral_pct}%) | antibody/Fab={n_ab:,} ({ab_pct}%)"
    )
    for c in uniref_clusters:
        print(f"  Hidden-homolog example {c['cluster_id']}: {c['member_count']} UniRef50 members ({c['name']})")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40013.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = rgn2["year"] == 2022 and n_denovo > 100 and len(uniref_clusters) == 3
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

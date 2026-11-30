#!/usr/bin/env python3
"""
PHYS-20342 Spec Audit Script (zero external dependencies, Python 3.12 stdlib only)
Paper: "Fuzzy Community Detection in Complex Networks: A Survey of Theoretical Foundations, Algorithms, and Open Problems"
DOI:   https://doi.org/10.1109/tcss.2026.3732144

Checks:
1. Live OpenAlex + Crossref metadata audit (venue, OA status, abstract, topics, citations)
   and canonical LFR overlapping benchmark anchor (Lancichinetti & Fortunato 2009).
2. Local catalog inspection of PHYS-20342 (tier1_formal / exact_numeric_verifier mismatch,
   pending verifier path, 185-char boilerplate, subfield mistagging).
3. Deterministic FCD evaluation-loophole simulation on a planted 10-node overlapping
   fuzzy network (two K_6 cliques sharing 2 bridge nodes):
   - Unidirectional cover recall vs bidirectional F1 & Campello (2007) Fuzzy Rand Index
   - Fuzzy modularity Q_f (Nepusz et al. 2008 membership-product formulation)
   - Bridge-node continuous L1 membership error (crisp argmax vs uniform vs true fuzzy)
"""

from __future__ import annotations

import json
import math
import pathlib
import time
import urllib.error
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolved.science)"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = pathlib.Path(__file__).resolve().with_name("jakeybakeypants-audit-phys-20342-results.json")

DOI_TARGET = "10.1109/tcss.2026.3732144"
LFR_DOI = "10.1103/physreve.80.016118"


def fetch_json(url: str, retries: int = 3) -> dict[str, Any]:
    last_err: Exception | None = None
    for attempt in range(retries):
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                return {"ok": True, "status": resp.status, "data": json.loads(resp.read().decode("utf-8"))}
        except urllib.error.HTTPError as e:
            if e.code in (429, 503) and attempt + 1 < retries:
                time.sleep(1.5 * (2**attempt))
                last_err = e
                continue
            return {"ok": False, "status": e.code, "error": str(e)}
        except Exception as e:
            last_err = e
            if attempt + 1 < retries:
                time.sleep(1.0)
                continue
            return {"ok": False, "status": None, "error": repr(e)}
    return {"ok": False, "status": None, "error": repr(last_err)}


def reconstruct_abstract(inv_idx: dict[str, list[int]] | None) -> str:
    if not inv_idx:
        return ""
    words = sorted((pos, w) for w, positions in inv_idx.items() for pos in positions)
    return " ".join(w for _, w in words)


def build_planted_fuzzy_graph() -> tuple[int, list[tuple[int, int]], list[list[float]]]:
    """
    Two K_6 cliques sharing bridge nodes {4, 5}:
      Clique A: {0, 1, 2, 3, 4, 5}
      Clique B: {4, 5, 6, 7, 8, 9}
    N = 10 nodes, 29 undirected edges.
    True fuzzy membership matrix U*:
      nodes 0..3 -> [1.0, 0.0]
      nodes 4..5 -> [0.5, 0.5]
      nodes 6..9 -> [0.0, 1.0]
    """
    n = 10
    edges_set: set[tuple[int, int]] = set()
    clique_a = [0, 1, 2, 3, 4, 5]
    clique_b = [4, 5, 6, 7, 8, 9]
    for grp in (clique_a, clique_b):
        for i in range(len(grp)):
            for j in range(i + 1, len(grp)):
                u, v = min(grp[i], grp[j]), max(grp[i], grp[j])
                edges_set.add((u, v))
    edges = sorted(edges_set)
    u_true = []
    for i in range(n):
        if i <= 3:
            u_true.append([1.0, 0.0])
        elif i in (4, 5):
            u_true.append([0.5, 0.5])
        else:
            u_true.append([0.0, 1.0])
    return n, edges, u_true


def fuzzy_modularity(n: int, edges: list[tuple[int, int]], u: list[list[float]]) -> float:
    """
    Nepusz et al. (2008, Phys. Rev. E 77, 016107) soft/fuzzy modularity:
      Q_f = (1 / 2m) * sum_{i,j} (A_ij - k_i * k_j / 2m) * s_ij
    where s_ij = sum_c u_ic * u_jc (fuzzy co-membership similarity, s_ij in [0,1]).
    """
    adj = [[0.0] * n for _ in range(n)]
    deg = [0.0] * n
    for a, b in edges:
        adj[a][b] = 1.0
        adj[b][a] = 1.0
        deg[a] += 1.0
        deg[b] += 1.0
    two_m = 2.0 * len(edges)
    k = len(u[0])
    total = 0.0
    for i in range(n):
        for j in range(n):
            s_ij = sum(u[i][c] * u[j][c] for c in range(k))
            total += (adj[i][j] - (deg[i] * deg[j]) / two_m) * s_ij
    return round(total / two_m, 6)


def fuzzy_rand_index(u_pred: list[list[float]], u_true: list[list[float]]) -> float:
    """
    Campello (2007) Fuzzy Rand Index (L_1 distance over normalized pair co-memberships).
    For each pair (i < j):
      E_pred(i,j) = sum_c min(u_pred[i][c], u_pred[j][c])  (bounded in [0,1] for stochastic U)
      E_true(i,j) = sum_c min(u_true[i][c], u_true[j][c])
      FRI = 1 - sum_{i<j} |E_pred(i,j) - E_true(i,j)| / C(n,2)
    """
    n = len(u_true)
    k_p = len(u_pred[0])
    k_t = len(u_true[0])
    pairs = n * (n - 1) // 2
    diff_sum = 0.0
    for i in range(n):
        for j in range(i + 1, n):
            ep = min(1.0, sum(min(u_pred[i][c], u_pred[j][c]) for c in range(k_p)))
            et = min(1.0, sum(min(u_true[i][c], u_true[j][c]) for c in range(k_t)))
            diff_sum += abs(ep - et)
    return round(1.0 - diff_sum / pairs, 6)


def cover_scores(u_pred: list[list[float]], u_true: list[list[float]], thresh: float = 0.2) -> dict[str, float]:
    """
    Thresholded community sets (u_ic >= thresh) evaluating:
      - unidirectional_recall: mean_{c in true} max_{j in pred} Jaccard(T_c, P_j)
      - reverse_precision:     mean_{j in pred} max_{c in true} Jaccard(P_j, T_c)
      - bidirectional_f1:      harmonic mean of unidirectional_recall and reverse_precision
    """
    n = len(u_true)
    true_sets = [{i for i in range(n) if u_true[i][c] >= thresh} for c in range(len(u_true[0]))]
    pred_sets = [{i for i in range(n) if u_pred[i][j] >= thresh} for j in range(len(u_pred[0]))]
    pred_sets = [p for p in pred_sets if p]

    def jaccard(a: set[int], b: set[int]) -> float:
        return len(a & b) / len(a | b) if (a or b) else 0.0

    rec = sum(max((jaccard(t, p) for p in pred_sets), default=0.0) for t in true_sets) / len(true_sets)
    prec = (
        sum(max((jaccard(p, t) for t in true_sets), default=0.0) for p in pred_sets) / len(pred_sets)
        if pred_sets
        else 0.0
    )
    f1 = (2.0 * rec * prec / (rec + prec)) if (rec + prec) > 0 else 0.0
    return {
        "k_active_pred": len(pred_sets),
        "unidirectional_cover_recall": round(rec, 4),
        "reverse_cover_precision": round(prec, 4),
        "bidirectional_cover_f1": round(f1, 4),
    }


def bridge_l1_error(u_pred: list[list[float]], u_true: list[list[float]], bridges: tuple[int, ...] = (4, 5)) -> float | None:
    if len(u_pred[0]) != len(u_true[0]):
        return None
    # Match columns using best permutation of 2 true communities
    errs = []
    for perm in ((0, 1), (1, 0)):
        tot = 0.0
        for b in bridges:
            tot += abs(u_pred[b][perm[0]] - u_true[b][0]) + abs(u_pred[b][perm[1]] - u_true[b][1])
        errs.append(tot / len(bridges))
    return round(min(errs), 4)


def main() -> None:
    shard = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    items = shard if isinstance(shard, list) else shard.get("problems", [])
    catalog_entry = next(it for it in items if it.get("id") == "PHYS-20342")

    oa_work = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI_TARGET}")
    oa_topic = fetch_json("https://api.openalex.org/topics/T10064")
    crossref_work = fetch_json(f"https://api.crossref.org/works/{DOI_TARGET}")
    lfr_work = fetch_json(f"https://api.openalex.org/works/https://doi.org/{LFR_DOI}")

    oa_d = oa_work.get("data", {}) if oa_work.get("ok") else {}
    cr_d = crossref_work.get("data", {}).get("message", {}) if crossref_work.get("ok") else {}
    lfr_d = lfr_work.get("data", {}) if lfr_work.get("ok") else {}

    n, edges, u_true = build_planted_fuzzy_graph()

    # Candidate partitions illustrating FCD evaluation loopholes
    u_crisp_argmax = [[1.0, 0.0] if i <= 4 else [0.0, 1.0] for i in range(n)]
    u_uniform_k2 = [[0.5, 0.5] for _ in range(n)]
    u_single_k1 = [[1.0] for _ in range(n)]
    # Exploit: possibilistic overlapping cover spam (u_ic in [0,1] without row-sum constraint)
    # Emits the 2 true cliques PLUS 6 noisy/overlapping subsets to saturate unidirectional recall
    extra_subsets = [
        [0, 1, 2, 3, 4, 5],  # exact A
        [4, 5, 6, 7, 8, 9],  # exact B
        [0, 1, 2, 3, 4],
        [1, 2, 3, 4, 5],
        [4, 5, 6, 7, 8],
        [5, 6, 7, 8, 9],
        [0, 2, 4, 6, 8],
        [1, 3, 5, 7, 9],
    ]
    u_cover_spam = [[1.0 if i in s else 0.0 for s in extra_subsets] for i in range(n)]

    strategies = {
        "ground_truth_fuzzy": u_true,
        "crisp_argmax_forces_bridge_to_A": u_crisp_argmax,
        "uniform_fuzzy_dilution_0.5_0.5": u_uniform_k2,
        "single_giant_community_K1": u_single_k1,
        "redundant_8_community_cover_spam": u_cover_spam,
    }

    sim_results = {}
    for name, u_pred in strategies.items():
        cov = cover_scores(u_pred, u_true, thresh=0.2)
        sim_results[name] = {
            "K_total": len(u_pred[0]),
            "fuzzy_modularity_Qf": fuzzy_modularity(n, edges, u_pred),
            "fuzzy_rand_index_Campello2007": fuzzy_rand_index(u_pred, u_true),
            "bridge_node_L1_error": bridge_l1_error(u_pred, u_true),
            **cov,
        }

    # Verify normalized entropy / effective K diagnostic for uniform dilution vs true fuzzy
    entropy_true = round(
        sum(-sum(p * math.log2(p) for p in row if p > 0) for row in u_true) / n, 4
    )
    entropy_uniform = round(
        sum(-sum(p * math.log2(p) for p in row if p > 0) for row in u_uniform_k2) / n, 4
    )

    report = {
        "problem_id": "PHYS-20342",
        "catalog_audit": {
            "title": catalog_entry["title"],
            "domain": catalog_entry["domain"],
            "field": catalog_entry["field"],
            "subfield": catalog_entry["subfield"],
            "statement_length_chars": len(catalog_entry["statement"]),
            "statement_is_generic_boilerplate": catalog_entry["statement"].startswith("Peer-reviewed open frontier"),
            "verification_tier": catalog_entry["verification"]["tier"],
            "verification_adapter": catalog_entry["verification"]["adapter"],
            "verifier_repo": catalog_entry["verification"]["verifier_repo"],
            "verifier_dir_exists": (REPO_ROOT / catalog_entry["verification"]["verifier_repo"]).exists(),
        },
        "live_api_audit": {
            "openalex_work_id": oa_d.get("id"),
            "publication_year": oa_d.get("publication_year"),
            "cited_by_count": oa_d.get("cited_by_count"),
            "venue": ((oa_d.get("primary_location") or {}).get("source") or {}).get("display_name"),
            "authors": [a.get("author", {}).get("display_name") for a in oa_d.get("authorships", [])],
            "open_access": oa_d.get("open_access"),
            "openalex_abstract_chars": len(reconstruct_abstract(oa_d.get("abstract_inverted_index"))),
            "openalex_topics": [
                {
                    "id": t.get("id"),
                    "name": t.get("display_name"),
                    "field": (t.get("field") or {}).get("display_name"),
                    "domain": (t.get("domain") or {}).get("display_name"),
                }
                for t in oa_d.get("topics", [])
            ],
            "topic_T10064": {
                "display_name": oa_topic.get("data", {}).get("display_name"),
                "subfield": (oa_topic.get("data", {}).get("subfield") or {}).get("display_name"),
                "field": (oa_topic.get("data", {}).get("field") or {}).get("display_name"),
            },
            "crossref": {
                "container_title": cr_d.get("container-title"),
                "has_abstract": bool(cr_d.get("abstract")),
                "is_referenced_by_count": cr_d.get("is-referenced-by-count"),
            },
            "canonical_lfr_overlapping_benchmark": {
                "openalex_id": lfr_d.get("id"),
                "title": lfr_d.get("title"),
                "doi": f"https://doi.org/{LFR_DOI}",
                "cited_by_count": lfr_d.get("cited_by_count"),
                "oa_url": (lfr_d.get("open_access") or {}).get("oa_url"),
            },
        },
        "deterministic_fcd_loophole_simulation": {
            "graph": "Two K_6 cliques sharing 2 bridge nodes (N=10, M=29 edges)",
            "mean_shannon_membership_entropy_bits": {
                "ground_truth_fuzzy": entropy_true,
                "uniform_fuzzy_dilution": entropy_uniform,
            },
            "strategies": sim_results,
        },
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

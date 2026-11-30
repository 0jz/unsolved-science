#!/usr/bin/env python3
"""Reproducible specification & complexity-barrier audit for CS-10002.

Zero external dependencies (Python 3.12 stdlib only).
Checks repository verifier state, computes exact Forrelation (1-query BQP vs. PH/NP
oracle witness) and Grover/BBBV query-complexity ceilings, and queries Crossref/arXiv live.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def check_repo_state() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    data = json.loads(shard_path.read_text(encoding="utf-8"))
    probs = data if isinstance(data, list) else data.get("problems", [])
    entry = next(p for p in probs if p.get("id") == "CS-10002")
    verifier_rel = entry["verification"]["verifier_repo"]
    return {
        "problem_id": entry["id"],
        "title": entry["title"],
        "subfield": entry.get("subfield"),
        "tier": entry["verification"]["tier"],
        "adapter": entry["verification"]["adapter"],
        "verifier_repo": verifier_rel,
        "verifier_exists": (REPO_ROOT / verifier_rel).exists(),
        "source_count": len(entry.get("sources", [])),
    }


def forrelation_witness(n_even: int) -> dict:
    """Exact discrete Forrelation Phi_{f,g} on N = 2^n_even for a bent-function pair.

    For f(x) = x_0*x_1 ^ x_2*x_3 ^ ... (a bent function on even n) and g = f,
    the Hadamard transform H_N (-1)^f equals (-1)^g exactly, so |Phi_{f,g}| = 1.0
    and the 1-query BQP Forrelation test accepts with probability (1 + Phi^2)/2 = 1.0
    (vs. 0.5 for uncorrelated functions).
    """
    assert n_even % 2 == 0 and n_even >= 2
    n_pts = 1 << n_even

    def bent(x: int) -> int:
        acc = 0
        for b in range(0, n_even, 2):
            acc ^= ((x >> b) & 1) & ((x >> (b + 1)) & 1)
        return acc

    phi_bent = 0.0
    for x in range(n_pts):
        fx = bent(x)
        for y in range(n_pts):
            gy = bent(y)
            dot = (x & y).bit_count() & 1
            phi_bent += 1.0 if ((fx ^ dot ^ gy) & 1) == 0 else -1.0
    phi_bent /= n_pts ** 1.5

    # Compare against constant g(y) = 0 (uncorrelated with bent f: Phi = (-1)^{f(0)} / sqrt(N))
    phi_const = 0.0
    for x in range(n_pts):
        fx = bent(x)
        for y in range(n_pts):
            dot = (x & y).bit_count() & 1
            phi_const += 1.0 if ((fx ^ dot) & 1) == 0 else -1.0
    phi_const /= n_pts ** 1.5

    return {
        "n_bits": n_even,
        "domain_size_N": n_pts,
        "bent_pair_phi": round(phi_bent, 6),
        "bent_1query_bqp_accept_prob": round(0.5 * (1.0 + phi_bent**2), 6),
        "uncorrelated_phi": round(phi_const, 6),
        "uncorrelated_1query_bqp_accept_prob": round(0.5 * (1.0 + phi_const**2), 6),
    }


def bbbv_grover_table(ns: list[int]) -> list[dict]:
    """Exact Grover optimal query count & success probability illustrating BBBV Omega(2^{n/2})."""
    rows = []
    for n in ns:
        n_pts = 1 << n
        theta = math.asin(1.0 / math.sqrt(n_pts))
        k_opt = math.floor((math.pi / (4.0 * theta)) - 0.5)
        k_opt = max(1, k_opt)
        p_succ = math.sin((2 * k_opt + 1) * theta) ** 2
        rows.append(
            {
                "n_bits": n,
                "search_space_N": n_pts,
                "classical_worst_queries": n_pts,
                "grover_opt_queries": k_opt,
                "grover_success_prob": round(p_succ, 6),
                "quantum_speedup_ratio": round(n_pts / k_opt, 2),
            }
        )
    return rows


def fetch_crossref(dois: list[str]) -> list[dict]:
    results = []
    for doi in dois:
        url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=10) as resp:
                msg = json.loads(resp.read().decode("utf-8"))["message"]
            title = (msg.get("title") or [""])[0]
            year = (
                msg.get("published-print", {}).get("date-parts", [[None]])[0][0]
                or msg.get("published-online", {}).get("date-parts", [[None]])[0][0]
            )
            results.append(
                {
                    "doi": doi,
                    "status": "ok",
                    "title": title,
                    "year": year,
                    "is_referenced_by_count": msg.get("is-referenced-by-count"),
                }
            )
        except Exception as exc:
            results.append({"doi": doi, "status": f"error: {exc}"})
    return results


def fetch_arxiv(query: str, max_results: int = 3) -> list[dict]:
    url = (
        "https://export.arxiv.org/api/query?"
        + urllib.parse.urlencode({"search_query": query, "start": 0, "max_results": max_results})
    )
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            xml_bytes = resp.read()
        root = ET.fromstring(xml_bytes)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        out = []
        for entry in root.findall("atom:entry", ns):
            arxiv_id = (entry.findtext("atom:id", "", ns) or "").strip()
            title = " ".join((entry.findtext("atom:title", "", ns) or "").split())
            published = (entry.findtext("atom:published", "", ns) or "")[:10]
            out.append({"id": arxiv_id, "published": published, "title": title})
        return out
    except Exception as exc:
        return [{"status": f"error: {exc}"}]


def main() -> None:
    report = {
        "repo_check": check_repo_state(),
        "forrelation_oracle_witnesses": [
            forrelation_witness(2),
            forrelation_witness(4),
            forrelation_witness(6),
        ],
        "bbbv_grover_ceilings": bbbv_grover_table([8, 12, 16, 20]),
        "crossref_literature": fetch_crossref(
            [
                "10.1137/S0097539796300921",  # Bernstein & Vazirani 1997
                "10.1137/S0097539796300933",  # Bennett, Bernstein, Brassard, Vazirani 1997
                "10.1145/3313276.3316315",    # Raz & Tal 2019 (Oracle separation of BQP and PH)
            ]
        ),
        "arxiv_recent": fetch_arxiv('all:"BQP" AND all:"NP" AND cat:quant-ph', max_results=3),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

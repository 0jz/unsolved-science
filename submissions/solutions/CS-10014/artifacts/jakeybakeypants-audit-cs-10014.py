#!/usr/bin/env python3
"""Reproducible specification & bit-complexity audit for CS-10014.

Zero external dependencies (Python 3.12 stdlib only).
Checks repository verifier state & AI/ML misfiling, exhibits exact integer-verified
near-tie square-root sum instances that break IEEE-754 float64, tabulates the
2^{n+m} Bezout algebraic degree explosion vs. fixed-n solvability, and queries Crossref live.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
from decimal import Decimal, getcontext
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def check_repo_state() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    data = json.loads(shard_path.read_text(encoding="utf-8"))
    probs = data if isinstance(data, list) else data.get("problems", [])
    entry = next(p for p in probs if p.get("id") == "CS-10014")
    verifier_rel = entry["verification"]["verifier_repo"]
    return {
        "problem_id": entry["id"],
        "title": entry["title"],
        "subfield": entry.get("subfield"),
        "scinet_subfield_id": entry.get("scinet_subfield_id"),
        "tier": entry["verification"]["tier"],
        "adapter": entry["verification"]["adapter"],
        "verifier_repo": verifier_rel,
        "verifier_exists": (REPO_ROOT / verifier_rel).exists(),
        "source_count": len(entry.get("sources", [])),
    }


def float64_vs_exact_witnesses() -> dict:
    """Prove sqrt(a)+sqrt(b) > sqrt(c)+sqrt(d) by exact integer arithmetic while float64 fails."""
    m = 10**16
    a, b = m + 1, m + 2
    c, d = m, m + 3
    # Exact algebraic check: a + b == c + d, so (sqrt(a)+sqrt(b))^2 - (sqrt(c)+sqrt(d))^2
    # = 2*(sqrt(ab) - sqrt(cd)), which has the sign of a*b - c*d.
    exact_sum_diff = (a + b) - (c + d)
    exact_prod_diff = a * b - c * d
    f64_lhs = math.sqrt(a) + math.sqrt(b)
    f64_rhs = math.sqrt(c) + math.sqrt(d)

    getcontext().prec = 80
    dec_diff = (Decimal(a).sqrt() + Decimal(b).sqrt()) - (Decimal(c).sqrt() + Decimal(d).sqrt())

    # Harder n=2 witness at 10^24 where even Decimal(prec=30) fails:
    m2 = 10**24
    a2, b2 = m2 + 1, m2 + 2
    c2, d2 = m2, m2 + 3
    getcontext().prec = 30
    dec30_equal = (Decimal(a2).sqrt() + Decimal(b2).sqrt()) == (Decimal(c2).sqrt() + Decimal(d2).sqrt())
    getcontext().prec = 100
    dec100_diff = (Decimal(a2).sqrt() + Decimal(b2).sqrt()) - (Decimal(c2).sqrt() + Decimal(d2).sqrt())

    return {
        "instance_10e16": {
            "a_b": [a, b],
            "c_d": [c, d],
            "exact_sum_diff": exact_sum_diff,
            "exact_ab_minus_cd": exact_prod_diff,
            "true_relation": "lhs > rhs",
            "float64_reports_equal": f64_lhs == f64_rhs,
            "decimal80_gap": f"{dec_diff:.4e}",
        },
        "instance_10e24": {
            "input_bits_per_int": m2.bit_length(),
            "exact_ab_minus_cd": a2 * b2 - c2 * d2,
            "decimal30_reports_equal": dec30_equal,
            "decimal100_gap": f"{dec100_diff:.4e}",
        },
    }


def algebraic_degree_table(term_counts: list[int]) -> list[dict]:
    """Bezout / resultant polynomial degree 2^k for k = n + m radical terms."""
    return [
        {
            "total_radicals_k": k,
            "elimination_degree_2_pow_k": 1 << k,
        }
        for k in term_counts
    ]


def fetch_crossref(dois: list[str]) -> list[dict]:
    results = []
    for doi in dois:
        url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                msg = json.loads(resp.read().decode("utf-8"))["message"]
            title = " ".join((msg.get("title") or [""])[0].split())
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


def main() -> None:
    report = {
        "repo_check": check_repo_state(),
        "precision_failure_witnesses": float64_vs_exact_witnesses(),
        "algebraic_degree_explosion": algebraic_degree_table([2, 4, 8, 12, 16, 24, 32]),
        "crossref_literature": fetch_crossref(
            [
                "10.1017/s0962492900002774",  # Complexity theory and numerical analysis (1997)
                "10.1017/mag.2017.131",       # Sums of square roots (2017)
            ]
        ),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

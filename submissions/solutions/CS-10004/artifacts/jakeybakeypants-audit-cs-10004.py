#!/usr/bin/env python3
"""Reproducible specification & complexity-scaling audit for CS-10004.

Zero external dependencies (Python 3.12 stdlib only).
Checks repository verifier state & subfield misfiling, computes exact L-notation
vs. polynomial complexity scaling, benchmarks deterministic Pollard's rho on
consecutive integers vs. a balanced 60-bit semiprime, and queries Crossref/arXiv live.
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
    entry = next(p for p in probs if p.get("id") == "CS-10004")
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


def complexity_scaling_table(bit_lengths: list[int]) -> list[dict]:
    """Compare log2(ops) across classical factoring algorithms vs. polynomial b^3."""
    c_gnfs = (64.0 / 9.0) ** (1.0 / 3.0)
    ln2 = math.log(2.0)
    rows = []
    for b in bit_lengths:
        ln_n = b * ln2
        ln_ln_n = math.log(ln_n)
        log2_l_half = math.sqrt(ln_n * ln_ln_n) / ln2  # Lenstra-Pomerance L_N[1/2, 1]
        log2_gnfs = (c_gnfs * (ln_n ** (1.0 / 3.0)) * (ln_ln_n ** (2.0 / 3.0))) / ln2
        log2_poly_b3 = 3.0 * math.log2(b)
        rows.append(
            {
                "bits_b": b,
                "trial_div_log2_ops": round(0.5 * b, 2),
                "pollard_rho_log2_ops": round(0.25 * b, 2),
                "rigorous_L_half_log2_ops": round(log2_l_half, 2),
                "gnfs_L_third_log2_ops": round(log2_gnfs, 2),
                "poly_b3_log2_ops": round(log2_poly_b3, 2),
            }
        )
    return rows


def pollard_rho_steps(n: int) -> tuple[int, int]:
    """Deterministic Pollard's rho returning (non_trivial_factor, iteration_count)."""
    if n % 2 == 0:
        return 2, 1
    x, y, d, steps = 2, 2, 1, 0
    while d == 1:
        x = (x * x + 1) % n
        y = (y * y + 1) % n
        y = (y * y + 1) % n
        d = math.gcd(abs(x - y), n)
        steps += 1
        if d == n:
            x, y, d = 3, 3, 1
            while d == 1:
                x = (x * x + 2) % n
                y = (y * y + 2) % n
                y = (y * y + 2) % n
                d = math.gcd(abs(x - y), n)
                steps += 1
            break
    return d, steps


def average_vs_semiprime_witness() -> dict:
    """Demonstrate why random/consecutive integers fail to test worst-case semiprimes."""
    base = 10**12
    steps_list = []
    for k in range(200):
        n = base + k
        # Filter out primes deterministically using small trial bound or check gcd
        # Use quick deterministic check for small composite/prime separation via pow
        _, st = pollard_rho_steps(n) if any(n % p == 0 for p in (2, 3, 5, 7, 11, 13)) else (1, 0)
        if st > 0:
            steps_list.append(st)
    # Balanced 60-bit semiprime: p = 1000000007, q = 1000000009
    p, q = 1_000_000_007, 1_000_000_009
    n_semi = p * q
    factor, semi_steps = pollard_rho_steps(n_semi)
    return {
        "easy_small_factor_sample_count": len(steps_list),
        "easy_sample_median_rho_steps": sorted(steps_list)[len(steps_list) // 2],
        "balanced_semiprime": n_semi,
        "semiprime_bits": n_semi.bit_length(),
        "recovered_factor": factor,
        "semiprime_rho_steps": semi_steps,
    }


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
        "complexity_scaling_log2_ops": complexity_scaling_table([64, 128, 256, 512, 1024, 2048]),
        "average_vs_semiprime_witness": average_vs_semiprime_witness(),
        "crossref_literature": fetch_crossref(
            [
                "10.1090/s0894-0347-1992-1137100-0",  # Lenstra & Pomerance 1992
                "10.1007/bfb0091539",                 # Lenstra et al. 1993 (NFS)
                "10.1137/s0036144598347011",          # Shor 1999 (SIAM Review)
            ]
        ),
        "arxiv_recent": fetch_arxiv('all:"integer factorization" AND all:"polynomial" AND cat:cs.CC', max_results=3),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

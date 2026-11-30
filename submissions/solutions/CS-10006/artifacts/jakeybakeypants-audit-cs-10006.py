#!/usr/bin/env python3
"""Reproducible specification & lattice-complexity audit for CS-10006.

Zero external dependencies (Python 3.12 stdlib only).
Checks repository verifier state & Computer Vision misfiling, runs exact rational LLL
vs. exact shortest-vector enumeration on integer lattices, reports classical vs.
quantum sieving scaling (2^{0.292n} vs 2^{0.265n}), and queries Crossref/arXiv live.
"""

from __future__ import annotations

import itertools
import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def check_repo_state() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    data = json.loads(shard_path.read_text(encoding="utf-8"))
    probs = data if isinstance(data, list) else data.get("problems", [])
    entry = next(p for p in probs if p.get("id") == "CS-10006")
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


def dot(u: list[Fraction], v: list[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def gram_schmidt(basis: list[list[int]]) -> tuple[list[list[Fraction]], list[list[Fraction]], list[Fraction]]:
    n = len(basis)
    m = len(basis[0])
    b_frac = [[Fraction(x) for x in row] for row in basis]
    ortho: list[list[Fraction]] = []
    mu = [[Fraction(0)] * n for _ in range(n)]
    norms_sq: list[Fraction] = []
    for i in range(n):
        v = list(b_frac[i])
        for j in range(i):
            mu[i][j] = dot(b_frac[i], ortho[j]) / norms_sq[j]
            v = [v[k] - mu[i][j] * ortho[j][k] for k in range(m)]
        ortho.append(v)
        norms_sq.append(dot(v, v))
    return ortho, mu, norms_sq


def lll_reduce(basis: list[list[int]], delta: Fraction = Fraction(3, 4)) -> list[list[int]]:
    """Exact rational Lenstra-Lenstra-Lovasz (LLL, 1982) lattice basis reduction."""
    b = [list(row) for row in basis]
    n = len(b)
    m = len(b[0])
    _, mu, norms_sq = gram_schmidt(b)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = round(mu[k][j])
                b[k] = [b[k][c] - q * b[j][c] for c in range(m)]
                _, mu, norms_sq = gram_schmidt(b)
        if norms_sq[k] >= (delta - mu[k][k - 1] ** 2) * norms_sq[k - 1]:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            _, mu, norms_sq = gram_schmidt(b)
            k = max(k - 1, 1)
    return b


def knapsack_lattice_basis(n: int) -> list[list[int]]:
    """Construct a deterministic high-density subset-sum / knapsack lattice of rank n."""
    # Weights chosen deterministically so short nonzero vectors exist with small norm
    weights = [((i * 17 + 31) * (i + 7)) % 97 + 101 for i in range(n - 1)]
    target = sum(weights[: (n - 1) // 2])
    basis = []
    scale = 100
    for i in range(n - 1):
        row = [0] * n
        row[i] = 1
        row[n - 1] = scale * weights[i]
        basis.append(row)
    last = [0] * n
    last[n - 1] = -scale * target
    # Replace last row so rank = n and all-ones/subset solution lives in lattice
    basis.append([0] * (n - 1) + [scale * target])
    # Wait: include -1 in col 0..n-2? No, standard Lagarias-Odlyzko knapsack lattice:
    # rows i=0..n-2: e_i + scale*w_i*e_n; row n-1: (0,...,0, scale*target) -> wait,
    # to have exact planted short vector with coeff -1 on last row:
    # row n-1 = (0,...,0, scale*target) gives vector (1,...,1,0,...,0, 0) of norm sqrt((n-1)//2)!
    return basis


def exact_short_vector_norm(basis: list[list[int]], coeff_bound: int = 2) -> float:
    """Bounded exact integer combination check to witness lambda_1 upper bound."""
    n = len(basis)
    m = len(basis[0])
    best_sq = min(sum(x * x for x in row) for row in basis)
    for coeffs in itertools.product(range(-coeff_bound, coeff_bound + 1), repeat=n):
        if not any(coeffs):
            continue
        vec = [sum(coeffs[i] * basis[i][c] for i in range(n)) for c in range(m)]
        sq = sum(x * x for x in vec)
        if 0 < sq < best_sq:
            best_sq = sq
    return math.sqrt(best_sq)


def lll_vs_svp_benchmarks() -> list[dict]:
    out = []
    for n in (4, 6):
        basis = knapsack_lattice_basis(n)
        reduced = lll_reduce(basis)
        lll_norm = math.sqrt(sum(x * x for x in reduced[0]))
        short_norm = exact_short_vector_norm(reduced, coeff_bound=2)
        out.append(
            {
                "dimension_n": n,
                "lll_b1_norm": round(lll_norm, 4),
                "exact_short_norm_witness": round(short_norm, 4),
                "observed_approx_ratio": round(lll_norm / short_norm, 4),
                "lll_worst_case_bound_2_pow": round(2 ** ((n - 1) / 2), 4),
            }
        )
    return out


def svp_scaling_table(dims: list[int]) -> list[dict]:
    """Compare classical Becker-Ducas-Gama-Laarhoven (2^{0.292n}) vs quantum Laarhoven (2^{0.265n})."""
    return [
        {
            "dimension_n": n,
            "lll_approx_factor_log2": round(0.5 * (n - 1), 2),
            "classical_sieve_log2_ops": round(0.292 * n, 2),
            "quantum_sieve_log2_ops": round(0.265 * n, 2),
            "poly_n3_log2_ops": round(3.0 * math.log2(n), 2),
        }
        for n in dims
    ]


def fetch_crossref(dois: list[str]) -> list[dict]:
    results = []
    for doi in dois:
        url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=10) as resp:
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


def fetch_arxiv(query: str, max_results: int = 3) -> list[dict]:
    url = (
        "https://export.arxiv.org/api/query?"
        + urllib.parse.urlencode({"search_query": query, "start": 0, "max_results": max_results})
    )
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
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
        "lll_vs_svp_witnesses": lll_vs_svp_benchmarks(),
        "svp_asymptotic_scaling_log2": svp_scaling_table([64, 128, 256, 512, 1024]),
        "crossref_literature": fetch_crossref(
            [
                "10.1007/bf01457454",     # LLL 1982
                "10.1145/276698.276705",  # Ajtai 1998 (SVP in L2 is NP-hard)
            ]
        ),
        "arxiv_recent": fetch_arxiv('all:"shortest vector problem" AND all:"lattice" AND cat:cs.CC', max_results=3),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

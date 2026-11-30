#!/usr/bin/env python3
"""Deterministic spec audit and lattice distinct-distances analysis for ARXC-30039.

Fetches live arXiv abstract and HTML structure for arXiv:1406.1949v3
("Distinct Distances: Open Problems and Current Bounds", Adam Sheffer 2014),
counts numbered Problem/Conjecture entries, audits local catalog and verifier state,
and computes exact 2D (n x n) and 3D (n x n x n) integer-lattice distinct squared
distances vs. Erdős O(N / sqrt(ln N)) and O(N^(2/3)) scaling to formalize ARXC-30039-B1.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/1406.1949v3"
ARXIV_HTML_URL = "https://arxiv.org/html/1406.1949v3"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_arxiv_abs_and_html() -> tuple[dict, dict]:
    headers = {"User-Agent": "Mozilla/5.0 (unsolved-science-spec-audit/1.0)"}
    with urllib.request.urlopen(urllib.request.Request(ARXIV_ABS_URL, headers=headers), timeout=20) as r:
        abs_html = r.read().decode("utf-8", errors="ignore")
    titles = re.findall(r'<meta name="citation_title" content="(.*?)"', abs_html)
    authors = re.findall(r'<meta name="citation_author" content="(.*?)"', abs_html)
    dates = re.findall(r'<meta name="citation_date" content="(.*?)"', abs_html)
    subj_m = re.search(r'<td class="tablecell subjects">(.*?)</td>', abs_html, re.S)
    subjects_text = " ".join(re.sub(r"<[^>]+>", "", subj_m.group(1)).split()) if subj_m else ""
    abs_m = re.search(r'<blockquote class="abstract mathjax">(.*?)</blockquote>', abs_html, re.S)
    abs_text = " ".join(re.sub(r"<[^>]+>", "", abs_m.group(1)).split()) if abs_m else ""
    if abs_text.startswith("Abstract:"):
        abs_text = abs_text[len("Abstract:"):].strip()

    with urllib.request.urlopen(urllib.request.Request(ARXIV_HTML_URL, headers=headers), timeout=25) as r:
        paper_html = r.read().decode("utf-8", errors="ignore")
    headings = [
        " ".join(re.sub(r"<[^>]+>", "", h).split())
        for h in re.findall(r"<h[1-4][^>]*>(.*?)</h[1-4]>", paper_html, re.S)
    ]
    plain_text = " ".join(re.sub(r"<[^>]+>", " ", paper_html).split())
    prob_nums = sorted({
        int(m.group(1))
        for m in re.finditer(r"\bProblem\s+(\d+)\b", plain_text)
    })

    meta = {
        "arxiv_id": "1406.1949v3",
        "title": titles[0] if titles else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
        "authors": authors,
        "subjects": subjects_text,
        "abstract_char_count": len(abs_text),
    }
    html_info = {
        "html_bytes": len(paper_html),
        "section_heading_count": len(headings),
        "numbered_problem_count": len(prob_nums),
        "numbered_problem_range": [min(prob_nums), max(prob_nums)] if prob_nums else [],
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30039"), None)
    if rec is None:
        raise RuntimeError("ARXC-30039 not found in formal-sciences.json")
    verifier_rel = rec.get("verification", {}).get("verifier_repo", "")
    verifier_path = REPO_ROOT / verifier_rel if verifier_rel else None
    return {
        "catalog_field": rec.get("field"),
        "catalog_subfield": rec.get("subfield"),
        "catalog_scinet_subfield_id": rec.get("scinet_subfield_id"),
        "catalog_tier": rec.get("verification", {}).get("tier"),
        "catalog_adapter": rec.get("verification", {}).get("adapter"),
        "catalog_verifier_repo": verifier_rel,
        "verifier_repo_exists": bool(verifier_path and verifier_path.exists()),
        "catalog_statement_char_count": len(rec.get("statement", "")),
        "catalog_impact_rank": rec.get("impact_rank"),
    }


def lattice_2d_distinct_distances(n: int) -> int:
    """Exact count of positive squared distances dx^2 + dy^2 for 0 <= dx, dy < n."""
    dists = set()
    for dx in range(n):
        for dy in range(dx, n):
            if dx > 0 or dy > 0:
                dists.add(dx * dx + dy * dy)
    return len(dists)


def lattice_3d_distinct_distances(n: int) -> int:
    """Exact count of positive squared distances dx^2 + dy^2 + dz^2 for 0 <= dx, dy, dz < n."""
    dists = set()
    for dx in range(n):
        for dy in range(dx, n):
            for dz in range(dy, n):
                if dx > 0 or dy > 0 or dz > 0:
                    dists.add(dx * dx + dy * dy + dz * dz)
    return len(dists)


def compute_distinct_distance_metrics() -> dict:
    grid_2d_rows = []
    for n in (4, 8, 12, 16, 20, 32):
        N = n * n
        d_count = lattice_2d_distinct_distances(n)
        erdos_scale = N / math.sqrt(math.log(N))
        guth_katz_scale = N / math.log(N)
        grid_2d_rows.append({
            "grid_n": n,
            "points_N": N,
            "exact_distinct_distances": d_count,
            "ratio_over_N": round(d_count / N, 6),
            "ratio_over_N_div_sqrt_lnN": round(d_count / erdos_scale, 6),
            "ratio_over_N_div_lnN": round(d_count / guth_katz_scale, 6),
        })

    grid_3d_rows = []
    for n in (3, 5, 8, 10, 12):
        N = n * n * n
        d_count = lattice_3d_distinct_distances(n)
        grid_3d_rows.append({
            "grid_n": n,
            "points_N": N,
            "exact_distinct_distances": d_count,
            "ratio_over_N_pow_2_3": round(d_count / (N ** (2.0 / 3.0)), 6),
        })

    return {
        "lattice_2d_erdos_scaling": grid_2d_rows,
        "lattice_3d_scaling": grid_3d_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_distinct_distance_metrics()
    report = {
        "problem_id": "ARXC-30039",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "distinct_distance_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

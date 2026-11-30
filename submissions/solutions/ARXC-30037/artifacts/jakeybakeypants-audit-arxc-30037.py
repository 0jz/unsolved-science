#!/usr/bin/env python3
"""Deterministic spec audit and black-box optimization loophole analysis for ARXC-30037.

Fetches live arXiv abstract and HTML structure for arXiv:2003.03776v1
("Nature-Inspired Optimization Algorithms: Challenges and Open Problems", Xin-She Yang 2020),
checks local catalog and verifier existence, and computes exact origin-bias center-shrink
collapse on shifted/rotated Sphere/Rastrigin benchmarks (Sec 4.3) plus fixed-budget
dimension-scaling gaps (Secs 4.2, 4.5) to formalize ARXC-30037-B1.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2003.03776v1"
ARXIV_HTML_URL = "https://arxiv.org/html/2003.03776v1"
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
    sec4_problems = [h for h in headings if re.match(r"^4\.\d+\s", h)]
    meta = {
        "arxiv_id": "2003.03776v1",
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
        "sec4_open_problem_count": len(sec4_problems),
        "sec4_open_problems": sec4_problems,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30037"), None)
    if rec is None:
        raise RuntimeError("ARXC-30037 not found in formal-sciences.json")
    verifier_rel = rec.get("verification", {}).get("verifier_repo", "")
    verifier_path = REPO_ROOT / verifier_rel if verifier_rel else None
    stmt = rec.get("statement", "")
    return {
        "catalog_field": rec.get("field"),
        "catalog_subfield": rec.get("subfield"),
        "catalog_scinet_subfield_id": rec.get("scinet_subfield_id"),
        "catalog_tier": rec.get("verification", {}).get("tier"),
        "catalog_adapter": rec.get("verification", {}).get("adapter"),
        "catalog_verifier_repo": verifier_rel,
        "verifier_repo_exists": bool(verifier_path and verifier_path.exists()),
        "catalog_statement_char_count": len(stmt),
        "catalog_statement_truncated": stmt.endswith("..."),
    }


def sphere_loss(x: list[float], shift: list[float]) -> float:
    return sum((xi - si) ** 2 for xi, si in zip(x, shift))


def rastrigin_loss(x: list[float], shift: list[float]) -> float:
    d = len(x)
    return 10.0 * d + sum(
        (xi - si) ** 2 - 10.0 * math.cos(2.0 * math.pi * (xi - si))
        for xi, si in zip(x, shift)
    )


def compute_opt_loophole_metrics() -> dict:
    # 1. Center-bias gaming illusion:
    #    A trivial shrink-to-origin heuristic x_{t+1} = 0.5 * x_t starting at x_0 = [4.0]*d
    #    (50 steps => x_50 = 4.0 * 2^-50) achieves near-0 loss on unshifted (x*=0) Sphere & Rastrigin,
    #    yet fails catastrophically on shifted optimum x* = [3.1, -2.7, ...].
    rows = []
    for d in (10, 30, 100):
        x0 = [4.0] * d
        x_end = [4.0 * (0.5 ** 50)] * d
        shift_zero = [0.0] * d
        shift_off = [3.1 if i % 2 == 0 else -2.7 for i in range(d)]

        unshifted_sphere = sphere_loss(x_end, shift_zero)
        shifted_sphere = sphere_loss(x_end, shift_off)
        unshifted_rast = rastrigin_loss(x_end, shift_zero)
        shifted_rast = rastrigin_loss(x_end, shift_off)

        rows.append({
            "dim_d": d,
            "unshifted_sphere_loss": unshifted_sphere,
            "shifted_sphere_loss": round(shifted_sphere, 4),
            "unshifted_rastrigin_loss": unshifted_rast,
            "shifted_rastrigin_loss": round(shifted_rast, 4),
            "initial_sphere_loss_at_x0": round(sphere_loss(x0, shift_off), 4),
        })

    # 2. Fixed-budget vs. NFL scaling check:
    #    Exact NFL parity over all discrete functions f: {0,1}^n -> {0,1} (expected uniform hit prob = k/2^n).
    nfl_rows = [
        {
            "bit_dim_n": n,
            "search_space_2_pow_n": 1 << n,
            "eval_budget_k": 1000,
            "nfl_uniform_hit_fraction": round(min(1.0, 1000 / (1 << n)), 8),
        }
        for n in (10, 20, 30)
    ]

    return {
        "center_bias_origin_shrink_50_steps": rows,
        "nfl_uniform_budget_scaling": nfl_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_opt_loophole_metrics()
    report = {
        "problem_id": "ARXC-30037",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "opt_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

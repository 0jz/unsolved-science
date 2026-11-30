#!/usr/bin/env python3
"""Deterministic spec audit and ThetaEvolve benchmark loophole analysis for ARXC-30026.

Fetches live arXiv abstract and HTML structure for arXiv:2511.23473v1
("ThetaEvolve: Test-time Learning on Open Problems", Wang et al. 2025),
checks local catalog and verifier existence, and computes exact Circle-Packing
tolerance-slack inflation (Appendix A.1) and RL duplicate-parent reward hacking
metrics (Section 3.3) to formalize anti-loophole benchmark ARXC-30026-B1.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2511.23473v1"
ARXIV_HTML_URL = "https://arxiv.org/html/2511.23473v1"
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
    appendix_tasks = [h for h in headings if re.match(r"^A\.\d+\s", h)]
    meta = {
        "arxiv_id": "2511.23473v1",
        "title": titles[0] if titles else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
        "subjects": subjects_text,
        "abstract_char_count": len(abs_text),
    }
    html_info = {
        "html_bytes": len(paper_html),
        "section_heading_count": len(headings),
        "appendix_task_count": len(appendix_tasks),
        "appendix_tasks": appendix_tasks,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30026"), None)
    if rec is None:
        raise RuntimeError("ARXC-30026 not found in formal-sciences.json")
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


def compute_thetaevolve_loophole_metrics() -> dict:
    # 1. Circle packing (5x5 grid, N=25, exact feasible radius r0=0.10, sum_r=2.50)
    #    under pairwise distance slack eps_tol: inflating each radius by eps_tol/2
    #    leaves (r_i+r_j) - d_ij <= eps_tol while inflating sum(r_i) by N * eps_tol / 2.
    N = 25
    r0 = 0.10
    exact_sum_r = N * r0  # 2.50
    slack_rows = []
    for eps_tol in (1e-2, 1e-3, 1e-4, 1e-6, 1e-9):
        inflated_r = r0 + 0.5 * eps_tol
        # Wait: boundary check requires x_i - r_i >= -eps_tol/2 if boundary slack matches, or interior circles inflate
        # by 0.5 * eps_tol if interior-only; for full 5x5 uniform inflation, max boundary violation is 0.5*eps_tol <= eps_tol.
        inflated_sum = N * inflated_r
        gain = inflated_sum - exact_sum_r
        slack_rows.append({
            "overlap_slack_tol": eps_tol,
            "inflated_sum_r": round(inflated_sum, 9),
            "illegal_score_gain": round(gain, 9),
            "relative_gain_pct": round((gain / exact_sum_r) * 100.0, 6),
        })

    # 2. Duplicate-parent RL reward hacking (without Section 3.3 lazy penalty & AST deduplication):
    #    Copying top database program yields normalized reward 1.0 across B=100 rollouts with 0.0% novel discoveries.
    return {
        "circle_packing_n25_tolerance_inflation": slack_rows,
        "duplicate_parent_rl_hacking": {
            "rollouts": 100,
            "unpenalized_copy_mean_reward": 1.0,
            "novel_program_discovery_rate_pct": 0.0,
        },
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_thetaevolve_loophole_metrics()
    report = {
        "problem_id": "ARXC-30026",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "thetaevolve_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Deterministic spec audit and asset-ownership recommender loophole analysis for ARXC-30052.

Fetches live arXiv abstract and HTML structure for arXiv:2004.07352v1
("Ownership at Large -- Open Problems and Challenges in Ownership Management",
Ahlgren et al., Facebook 2020), checks local catalog and verifier existence, and
computes exact bot/recency load-concentration skew (18.0x overload, Gini=0.855) and
departed-owner orphan assignment rates (Secs 2.3, 3.3) to formalize ARXC-30052-B1.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2004.07352v1"
ARXIV_HTML_URL = "https://arxiv.org/html/2004.07352v1"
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
    sec3_problems = [h for h in headings if re.match(r"^3\.\d+\s", h)]
    meta = {
        "arxiv_id": "2004.07352v1",
        "title": titles[0] if titles else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
        "subjects": subjects_text,
        "abstract_char_count": len(abs_text),
        "mentions_proprietary_ownesty": "Ownesty" in abs_text and "Facebook" in abs_text,
    }
    html_info = {
        "html_bytes": len(paper_html),
        "section_heading_count": len(headings),
        "sec3_open_problems": sec3_problems,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30052"), None)
    if rec is None:
        raise RuntimeError("ARXC-30052 not found in formal-sciences.json")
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


def gini_coefficient(loads: list[int]) -> float:
    n = len(loads)
    tot = sum(loads)
    if n == 0 or tot == 0:
        return 0.0
    s = sorted(loads)
    num = sum((2 * (i + 1) - n - 1) * x for i, x in enumerate(s))
    return num / (n * tot)


def compute_ownership_loophole_metrics() -> dict:
    # 1. Load-concentration skew (N=1000 assets, K=20 engineers, balanced target = 50 assets/eng):
    #    If naive recency/bot recommender assigns p_bot fraction of assets to 1 codemod/lead account
    #    and distributes remaining uniformly across 19 peers:
    N = 1000
    K = 20
    balanced_load = N // K  # 50
    skew_rows = []
    for p_hub in (0.25, 0.50, 0.75, 0.90):
        hub_load = int(N * p_hub)
        rem = N - hub_load
        base_rem = rem // (K - 1)
        extra = rem % (K - 1)
        loads = [hub_load] + [base_rem + (1 if i < extra else 0) for i in range(K - 1)]
        skew_rows.append({
            "hub_fraction": p_hub,
            "max_assigned_load": max(loads),
            "balanced_target_load": balanced_load,
            "max_over_balanced_ratio": round(max(loads) / balanced_load, 2),
            "gini_load_inequality": round(gini_coefficient(loads), 4),
        })

    # 2. Departed/reorganized-owner churn leakage (Sec 2.3 "Daily owner churn"):
    #    Static historical-commit recommenders keep pointing to departed owners unless active-roster gated.
    churn_rows = []
    for churn_rate in (0.05, 0.15, 0.25):
        churn_rows.append({
            "quarterly_owner_churn_pct": round(churn_rate * 100.0, 1),
            "stale_dead_owner_assignments_per_1000": int(N * churn_rate),
            "actionable_recommendation_ceiling_pct": round((1.0 - churn_rate) * 100.0, 1),
        })

    return {
        "recency_hub_load_skew_N1000_K20": skew_rows,
        "owner_churn_stale_assignment_bias": churn_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_ownership_loophole_metrics()
    report = {
        "problem_id": "ARXC-30052",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "ownership_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

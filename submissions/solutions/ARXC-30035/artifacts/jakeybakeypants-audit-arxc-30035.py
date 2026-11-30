#!/usr/bin/env python3
"""Deterministic spec audit and serverless FaaS loophole analysis for ARXC-30035.

Fetches live arXiv abstract and HTML structure for arXiv:1706.03178v1
("Serverless Computing: Current Trends and Open Problems", Baldini et al. 2017),
checks local catalog and verifier existence, and computes exact cold-start p99
latency inflation, idle pre-warming memory-second blowup (Sec 6.1), and
synchronous-composition double-billing overhead (Secs 5.2, 6.2) to formalize ARXC-30035-B1.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/1706.03178v1"
ARXIV_HTML_URL = "https://arxiv.org/html/1706.03178v1"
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
    sec6_headings = [h for h in headings if h.startswith("6")]
    meta = {
        "arxiv_id": "1706.03178v1",
        "title": titles[0] if titles else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
        "subjects": subjects_text,
        "abstract_char_count": len(abs_text),
    }
    html_info = {
        "html_bytes": len(paper_html),
        "section_heading_count": len(headings),
        "section6_challenge_headings": sec6_headings,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30035"), None)
    if rec is None:
        raise RuntimeError("ARXC-30035 not found in formal-sciences.json")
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


def compute_serverless_loophole_metrics() -> dict:
    # 1. Cold-start latency inflation (t_warm = 20 ms, p_cold = 0.05) vs. idle pre-warming cost
    t_warm_ms = 20.0
    p_cold = 0.05
    cold_rows = []
    for t_cold_ms in (200.0, 500.0, 1000.0, 2000.0):
        mean_ms = (1.0 - p_cold) * t_warm_ms + p_cold * (t_warm_ms + t_cold_ms)
        # Since p_cold = 0.05 > 0.01, p99 latency hits cold path: t_warm + t_cold
        p99_ms = t_warm_ms + t_cold_ms
        cold_rows.append({
            "t_cold_ms": t_cold_ms,
            "warm_ms": t_warm_ms,
            "mean_ms_at_5pct_cold": round(mean_ms, 2),
            "p99_ms_at_5pct_cold": p99_ms,
            "p99_over_warm_ratio": round(p99_ms / t_warm_ms, 2),
        })

    # Idle pre-warming for sparse invocation every 60,000 ms (20 ms active):
    prewarm_cost_ratio = 60000.0 / t_warm_ms

    # 2. Synchronous orchestration double-billing + state-store roundtrip (t_fn=50 ms, t_state=15 ms)
    t_fn = 50.0
    t_state = 15.0
    double_bill_rows = []
    for M in (2, 5, 10):
        pure_compute_ms = M * t_fn
        state_io_ms = M * t_state
        blocked_coord_ms = pure_compute_ms + state_io_ms
        total_billed_ms = pure_compute_ms + state_io_ms + blocked_coord_ms
        double_bill_rows.append({
            "workflow_hops_M": M,
            "pure_compute_ms": pure_compute_ms,
            "total_billed_sync_ms": total_billed_ms,
            "billing_inflation_ratio": round(total_billed_ms / pure_compute_ms, 2),
            "overhead_pct": round((total_billed_ms - pure_compute_ms) / pure_compute_ms * 100.0, 2),
        })

    return {
        "cold_start_p99_vs_warm_5pct_burst": cold_rows,
        "idle_prewarm_60s_interval_mem_sec_blowup": prewarm_cost_ratio,
        "sync_composition_double_billing": double_bill_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_serverless_loophole_metrics()
    report = {
        "problem_id": "ARXC-30035",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "serverless_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

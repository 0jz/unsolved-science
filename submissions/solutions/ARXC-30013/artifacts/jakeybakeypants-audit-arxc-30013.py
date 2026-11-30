#!/usr/bin/env python3
"""Deterministic spec audit and incident-governance loophole analysis for ARXC-30013.

Fetches live arXiv abstract and HTML structure for arXiv:2607.05163v1
("Open Problems in AI Incident Governance", Sidhu et al. 2026), checks local
catalog and verifier existence, and computes exact classification, schema-collapse,
and reporting-delay censoring metrics to formalize anti-loophole benchmark ARXC-30013-B1.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2607.05163v1"
ARXIV_HTML_URL = "https://arxiv.org/html/2607.05163v1"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_arxiv_abs_and_html() -> tuple[dict, dict]:
    headers = {"User-Agent": "Mozilla/5.0 (unsolved-science-spec-audit/1.0)"}
    with urllib.request.urlopen(urllib.request.Request(ARXIV_ABS_URL, headers=headers), timeout=20) as r:
        abs_html = r.read().decode("utf-8", errors="ignore")
    titles = re.findall(r'<meta name="citation_title" content="(.*?)"', abs_html)
    authors = re.findall(r'<meta name="citation_author" content="(.*?)"', abs_html)
    dates = re.findall(r'<meta name="citation_date" content="(.*?)"', abs_html)
    subj_m = re.search(r'<span class="primary-subject">(.*?)</span>', abs_html)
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
    appendices = [h for h in headings if h.startswith("Appendix ")]

    meta = {
        "arxiv_id": "2607.05163v1",
        "title": titles[0] if titles else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
        "primary_subject": subj_m.group(1).strip() if subj_m else "",
        "abstract_char_count": len(abs_text),
    }
    html_info = {
        "html_bytes": len(paper_html),
        "section_heading_count": len(headings),
        "appendix_headings": appendices,
        "headings": headings,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30013"), None)
    if rec is None:
        raise RuntimeError("ARXC-30013 not found in formal-sciences.json")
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
        "catalog_statement_has_raw_latex": "\\textit" in stmt,
    }


def compute_governance_loophole_metrics() -> dict:
    # 1. Rare severe-incident accuracy paradox (p_severe in {0.05, 0.01, 0.002}):
    #    An "always non-severe" dummy classifier gets (1 - p_severe) accuracy, 0.0 recall, 0.0 F1.
    imbalance_rows = []
    for p in (0.05, 0.01, 0.002):
        imbalance_rows.append({
            "severe_incident_prevalence": p,
            "all_safe_accuracy_pct": round((1.0 - p) * 100, 3),
            "all_safe_severe_recall": 0.0,
            "all_safe_severe_f1": 0.0,
        })

    # 2. Multi-taxonomy specificity loss (coarse K_c=3 vs. fine K_f=12):
    k_coarse, k_fine = 3, 12
    info_loss_bits = math.log2(k_fine / k_coarse)

    # 3. Right-censored reporting-delay bias under discrete lag distribution:
    #    Suppose true incidents surface with cumulative reporting CDF:
    #    1d: 0.25, 7d: 0.50, 30d: 0.80, 90d: 1.00.
    #    Evaluating raw unadjusted count on a young deployment window T underestimates rate by (1 - CDF(T)).
    lag_cdf = [(1, 0.25), (7, 0.50), (30, 0.80), (90, 1.00)]
    censoring_rows = [
        {
            "window_days": d,
            "cumulative_reported_fraction": cdf,
            "raw_rate_underestimation_pct": round((1.0 - cdf) * 100, 2),
        }
        for d, cdf in lag_cdf
    ]

    return {
        "rare_incident_accuracy_paradox": imbalance_rows,
        "taxonomy_collapse_k12_to_k3": {
            "coarse_classes": k_coarse,
            "fine_classes": k_fine,
            "coarse_mapping_accuracy": 1.0,
            "fine_specificity_retained": k_coarse / k_fine,
            "conditional_entropy_loss_bits": round(info_loss_bits, 6),
        },
        "reporting_delay_censoring_bias": censoring_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_governance_loophole_metrics()
    report = {
        "problem_id": "ARXC-30013",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "governance_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

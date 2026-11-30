#!/usr/bin/env python3
"""Deterministic spec audit and measure-variational loophole analysis for ARXC-30053.

Fetches live arXiv abstract and HTML structure for arXiv:2306.11928v2
("[Vision Paper] Open Problem: Learning with Variational Objectives on Measures",
Cabannes & Domingo-Enrich 2023), checks local catalog and verifier existence, and
computes exact empirical-measure TV singularity (TV=1.0 for every continuous density vs
0.0 memorization at mu_hat_n) and Wasserstein n^{-1/d} / covering-number curse of
dimensionality metrics to formalize anti-loophole benchmark ARXC-30053-B1.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2306.11928v2"
ARXIV_HTML_URL = "https://arxiv.org/html/2306.11928v2"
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
    meta = {
        "arxiv_id": "2306.11928v2",
        "title": titles[0] if titles else "",
        "html_title": headings[0] if headings else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
        "authors": authors,
        "subjects": subjects_text,
        "abstract_char_count": len(abs_text),
    }
    html_info = {
        "html_bytes": len(paper_html),
        "section_heading_count": len(headings),
        "headings": headings,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30053"), None)
    if rec is None:
        raise RuntimeError("ARXC-30053 not found in formal-sciences.json")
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


def compute_measure_variational_loophole_metrics() -> dict:
    # 1. Empirical-measure memorization vs. continuous-density TV singularity:
    #    On two disjoint n=1000 empirical samples (train S_train, held-out test S_test)
    #    drawn from a continuous density on [0,1]^d, P(collision) = 0 almost surely:
    #    TV(mu_hat_train, mu_continuous) = 1.0, TV(mu_hat_train, mu_hat_test) = 1.0,
    #    while TV(mu_hat_train, mu_hat_train) = 0.0 (zero training loss, 100% overfitting!).
    singularity_summary = {
        "empirical_train_loss_on_self_tv": 0.0,
        "empirical_train_vs_continuous_pop_tv": 1.0,
        "empirical_train_vs_disjoint_test_tv": 1.0,
        "continuous_pop_vs_self_tv": 0.0,
    }

    # 2. Wasserstein empirical convergence scaling n^{-1/d} and 4-bin/axis covering number 4^d
    #    at n = 10,000 samples across d in {1, 2, 4, 10, 25, 50}:
    n = 10000
    dim_rows = []
    for d in (1, 2, 4, 10, 25, 50):
        w1_rate = n ** (-1.0 / d)
        bins = 4 ** d
        dim_rows.append({
            "dim_d": d,
            "n_samples": n,
            "dudley_n_pow_minus_1_over_d": round(w1_rate, 6),
            "ratio_over_d2_baseline": round(w1_rate / (n ** -0.5), 2),
            "grid_4_per_axis_bins": bins,
        })

    return {
        "unregularized_tv_empirical_singularity": singularity_summary,
        "wasserstein_curse_of_dimensionality_n10000": dim_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_measure_variational_loophole_metrics()
    report = {
        "problem_id": "ARXC-30053",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "measure_variational_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

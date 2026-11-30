#!/usr/bin/env python3
"""Deterministic spec audit and POMDP / representation-collapse loophole analysis for ARXC-30009.

Fetches live arXiv metadata and v2 HTML structure for arXiv:2406.03845v2
("Open Problem: Active Representation Learning", Milosevic et al. 2024),
checks local catalog and verifier existence, and computes exact information-theoretic
and Bayes-risk metrics exposing Noisy-TV exploration gaming, constant-encoder collapse,
and missing-benchmark loopholes to formalize ARXC-30009-B1.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request
import xml.etree.ElementTree as ET

ARXIV_API_URL = "https://export.arxiv.org/api/query?id_list=2406.03845"
ARXIV_HTML_URL = "https://arxiv.org/html/2406.03845v2"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_arxiv_metadata(url: str = ARXIV_API_URL) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        xml_bytes = resp.read()
    root = ET.fromstring(xml_bytes)
    ns = {"a": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}
    entry = root.find("a:entry", ns)
    if entry is None:
        raise RuntimeError("No entry returned from arXiv API")
    title = " ".join(entry.findtext("a:title", default="", namespaces=ns).split())
    published = entry.findtext("a:published", default="", namespaces=ns)
    updated = entry.findtext("a:updated", default="", namespaces=ns)
    authors = [
        " ".join(a.findtext("a:name", default="", namespaces=ns).split())
        for a in entry.findall("a:author", ns)
    ]
    categories = [c.attrib["term"] for c in entry.findall("a:category", ns)]
    primary_el = entry.find("arxiv:primary_category", ns)
    primary_category = primary_el.attrib["term"] if primary_el is not None else (categories[0] if categories else "")
    summary = " ".join(entry.findtext("a:summary", default="", namespaces=ns).split())
    return {
        "arxiv_id": "2406.03845",
        "title": title,
        "published": published,
        "updated": updated,
        "author_count": len(authors),
        "authors": authors,
        "primary_category": primary_category,
        "categories": categories,
        "abstract_char_count": len(summary),
    }


def inspect_arxiv_html(url: str = ARXIV_HTML_URL) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        html = resp.read().decode("utf-8", errors="ignore")
    headings = [
        " ".join(re.sub(r"<[^>]+>", "", h).split())
        for h in re.findall(r"<h[1-4][^>]*>(.*?)</h[1-4]>", html, re.S)
    ]
    return {
        "html_bytes": len(html),
        "section_heading_count": len(headings),
        "headings": headings,
    }


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30009"), None)
    if rec is None:
        raise RuntimeError("ARXC-30009 not found in formal-sciences.json")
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


def binary_entropy_bits(p: float) -> float:
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))


def exact_bsc_bayes_error(eps: float, n_looks: int) -> float:
    """Exact Bayes classification error for uniform binary Z observed n_looks times through BSC(eps)."""
    if n_looks == 0:
        return 0.5
    err = 0.0
    for k in range(n_looks + 1):
        # Posterior error of majority vote on n_looks i.i.d. BSC(eps) observations
        p_k_given_0 = math.comb(n_looks, k) * (eps ** k) * ((1.0 - eps) ** (n_looks - k))
        p_k_given_1 = math.comb(n_looks, k) * ((1.0 - eps) ** k) * (eps ** (n_looks - k))
        err += 0.5 * min(p_k_given_0, p_k_given_1)
    return err


def compute_arl_loophole_metrics() -> dict:
    # 1. Noisy-TV curiosity trap vs. informative scientific channel (uniform prior on binary Z)
    eps_sci = 0.05
    sci_mi_bits = 1.0 - binary_entropy_bits(eps_sci)  # symmetric BSC capacity = 1 - H2(eps)
    sci_marginal_entropy_bits = 1.0
    noisy_tv_bits = 8
    noisy_tv_mi_bits = 0.0

    # 2. Budgeted active sensing (T looks) across policies:
    #    - Constant representation collapse / Noisy-TV distractor: 0 effective scientific looks
    #    - Unfocused passive/low-SNR scan (eps=0.35)
    #    - Focused active scan (eps=0.05)
    budget_rows = []
    for T in (0, 1, 2, 3, 5, 7):
        err_collapse_or_tv = exact_bsc_bayes_error(0.5, T)
        err_low_snr = exact_bsc_bayes_error(0.35, T)
        err_active = exact_bsc_bayes_error(0.05, T)
        budget_rows.append({
            "budget_T": T,
            "collapse_or_noisy_tv_bayes_error": round(err_collapse_or_tv, 6),
            "passive_low_snr_eps035_bayes_error": round(err_low_snr, 6),
            "active_high_snr_eps005_bayes_error": round(err_active, 6),
        })

    return {
        "noisy_tv_vs_scientific_channel": {
            "scientific_bsc_eps": eps_sci,
            "scientific_marginal_entropy_bits": sci_marginal_entropy_bits,
            "scientific_mutual_info_bits": round(sci_mi_bits, 6),
            "noisy_tv_marginal_entropy_bits": float(noisy_tv_bits),
            "noisy_tv_mutual_info_bits": noisy_tv_mi_bits,
            "entropy_ratio_tv_over_sci": float(noisy_tv_bits) / sci_marginal_entropy_bits,
        },
        "budgeted_pomdp_bayes_error": budget_rows,
    }


def main() -> int:
    arxiv_meta = fetch_arxiv_metadata()
    html_info = inspect_arxiv_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_arl_loophole_metrics()
    report = {
        "problem_id": "ARXC-30009",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "arl_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

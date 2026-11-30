#!/usr/bin/env python3
"""Deterministic spec audit and constitutional-executor loophole analysis for ARXC-30025.

Fetches live arXiv abstract and HTML structure for arXiv:2606.30116v1
("Open Problems in Constitutional Preference Reconstruction", Clifford et al. 2026),
checks local catalog and verifier existence, and computes exact executor composition
ambiguity across fixed vote vectors (Problem 2) and abstention-coverage cherry-picking
(Problem 1) to formalize anti-loophole benchmark ARXC-30025-B1.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2606.30116v1"
ARXIV_HTML_URL = "https://arxiv.org/html/2606.30116v1"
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
    open_problems = [h for h in headings if h.startswith("3.") and "Problem " in h]
    meta = {
        "arxiv_id": "2606.30116v1",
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
        "open_problem_sections": open_problems,
        "headings": headings,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30025"), None)
    if rec is None:
        raise RuntimeError("ARXC-30025 not found in formal-sciences.json")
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
        "catalog_statement_has_raw_latex": "\\emph" in stmt or "``" in stmt,
    }


def compute_icai_loophole_metrics() -> dict:
    # 1. Executor Composition Ambiguity (Problem 2):
    #    Over all 2^3 = 8 non-abstaining vote vectors v = (v1, v2, v3) in {+1, -1}^3
    #    and all 3^3 = 27 ternary vote vectors v in {+1, 0, -1}^3:
    #    Compare Unweighted Majority sign(v1+v2+v3) vs. Lexicographic Priority (first non-zero v_i)
    #    vs. Weighted [3, 1, 1] executor.
    binary_vecs = list(itertools.product([1, -1], repeat=3))
    maj_vs_lex_agree_bin = sum(
        1 for v in binary_vecs
        if (1 if sum(v) > 0 else -1) == v[0]
    )

    ternary_vecs = [v for v in itertools.product([1, 0, -1], repeat=3) if any(x != 0 for x in v)]
    def maj_exec(v: tuple[int, ...]) -> int:
        s = sum(v)
        return 1 if s > 0 else (-1 if s < 0 else 0)

    def lex_exec(v: tuple[int, ...]) -> int:
        for x in v:
            if x != 0:
                return x
        return 0

    maj_vs_lex_agree_tern = sum(1 for v in ternary_vecs if maj_exec(v) == lex_exec(v))

    # 2. Coverage-vs-Accuracy Cherry-Picking (Problem 1):
    #    Reporting accuracy ONLY on covered pairs (coverage c) with 50% baseline on uncovered pairs
    coverage_rows = []
    for cov in (0.20, 0.40, 0.60, 0.80, 1.00):
        covered_acc = 0.95
        end_to_end_acc = cov * covered_acc + (1.0 - cov) * 0.50
        coverage_rows.append({
            "coverage": cov,
            "covered_only_accuracy_pct": round(covered_acc * 100.0, 2),
            "end_to_end_accuracy_with_tiebreak_pct": round(end_to_end_acc * 100.0, 2),
            "metric_inflation_gap_pct_pts": round((covered_acc - end_to_end_acc) * 100.0, 2),
        })

    return {
        "composition_ambiguity_3_principles": {
            "binary_configs_count": len(binary_vecs),
            "binary_majority_vs_lexicographic_agreement_pct": round(maj_vs_lex_agree_bin / len(binary_vecs) * 100.0, 2),
            "binary_irreducible_disagreement_pct": round((1.0 - maj_vs_lex_agree_bin / len(binary_vecs)) * 100.0, 2),
            "nonempty_ternary_configs_count": len(ternary_vecs),
            "ternary_majority_vs_lexicographic_agreement_pct": round(maj_vs_lex_agree_tern / len(ternary_vecs) * 100.0, 2),
            "ternary_irreducible_disagreement_pct": round((1.0 - maj_vs_lex_agree_tern / len(ternary_vecs)) * 100.0, 2),
        },
        "coverage_abstention_cherry_picking": coverage_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_icai_loophole_metrics()
    report = {
        "problem_id": "ARXC-30025",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "icai_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

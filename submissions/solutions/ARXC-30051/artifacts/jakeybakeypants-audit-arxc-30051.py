#!/usr/bin/env python3
"""Deterministic spec audit and LLM reasoning evaluation loophole analysis for ARXC-30051.

Fetches live arXiv abstract and HTML structure for arXiv:2503.22732v2
("Reasoning Beyond Limits: Advances and Open Problems for LLMs", 2025),
audits Robotics misclassification, 145-heading 27-LLM review conflation, 353-char
truncation, and missing verifier, and computes exact chained-reasoning compounding
error, test-time token-budget distortion, and contamination-inflation metrics
to formalize anti-loophole benchmark ARXC-30051-B1.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2503.22732v2"
ARXIV_HTML_URL = "https://arxiv.org/html/2503.22732v2"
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
    llm_subsecs = [h for h in headings if h.startswith("III-")]
    meta = {
        "arxiv_id": "2503.22732v2",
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
        "reviewed_llm_subsection_count": len(llm_subsecs),
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30051"), None)
    if rec is None:
        raise RuntimeError("ARXC-30051 not found in formal-sciences.json")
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


def compute_llm_reasoning_loophole_metrics() -> dict:
    # 1. Chained multi-step execution decay p_chain = p_step ** L
    chain_rows = []
    for p_step in (0.90, 0.95, 0.99):
        row = {"step_acc_pct": round(p_step * 100.0, 2)}
        for L in (1, 5, 10, 20, 50):
            row[f"L{L}_chain_acc_pct"] = round((p_step ** L) * 100.0, 2)
        chain_rows.append(row)

    # 2. Unbounded test-time CoT token blowup (500 tok @ 70% vs 16000 tok @ 82%)
    base_acc, base_tok = 70.0, 500
    long_acc, long_tok = 82.0, 16000
    base_eff = base_acc / (base_tok / 1000.0)
    long_eff = long_acc / (long_tok / 1000.0)

    # 3. Benchmark contamination inflation (p_leak=0.30 memorized @ 100%, clean @ 40%)
    clean_acc = 40.0
    leaked_acc = 0.30 * 100.0 + 0.70 * clean_acc

    return {
        "chained_reasoning_exponential_decay": chain_rows,
        "unbounded_test_time_token_distortion": {
            "short_cot_acc_pct": base_acc,
            "short_cot_tokens": base_tok,
            "short_acc_per_1k_tok": round(base_eff, 4),
            "long_cot_acc_pct": long_acc,
            "long_cot_tokens": long_tok,
            "long_acc_per_1k_tok": round(long_eff, 4),
            "token_multiplier": long_tok // base_tok,
            "efficiency_drop_ratio": round(base_eff / long_eff, 2),
        },
        "contamination_inflation_30pct_leak": {
            "true_uncontaminated_acc_pct": clean_acc,
            "reported_contaminated_acc_pct": leaked_acc,
            "inflation_pct_pts": round(leaked_acc - clean_acc, 2),
        },
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_llm_reasoning_loophole_metrics()
    report = {
        "problem_id": "ARXC-30051",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "llm_reasoning_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

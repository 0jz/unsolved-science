#!/usr/bin/env python3
"""Deterministic spec audit and LLM multi-agent loophole analysis for ARXC-30040.

Fetches live arXiv abstract and HTML structure for arXiv:2402.03578v3
("LLM Multi-Agent Systems: Challenges and Open Problems", Han et al. 2024),
checks local catalog and verifier existence, and computes exact compute-matched
Self-Consistency@K vs. Condorcet multi-agent majority accuracy and quadratic
O(M^2 R^2) broadcast context-token blowup to formalize ARXC-30040-B1.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2402.03578v3"
ARXIV_HTML_URL = "https://arxiv.org/html/2402.03578v3"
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
        "arxiv_id": "2402.03578v3",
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
        "headings": headings,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30040"), None)
    if rec is None:
        raise RuntimeError("ARXC-30040 not found in formal-sciences.json")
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


def majority_vote_acc(p: float, n_votes: int) -> float:
    acc = 0.0
    for k in range(n_votes + 1):
        prob = math.comb(n_votes, k) * (p ** k) * ((1.0 - p) ** (n_votes - k))
        if 2 * k > n_votes:
            acc += prob
        elif 2 * k == n_votes:
            acc += 0.5 * prob
    return acc


def compute_mas_loophole_metrics() -> dict:
    # 1. Compute-unmatched vs. compute-matched Self-Consistency@K (p0 = 0.65):
    #    M agents for R debate rounds takes K = M * (1 + R) LLM calls.
    p0 = 0.65
    compute_rows = []
    for M, R in ((3, 2), (5, 3), (7, 3)):
        total_calls = M * (1 + R)
        condorcet_r0 = majority_vote_acc(p0, M)
        sc_matched = majority_vote_acc(p0, total_calls)
        compute_rows.append({
            "agents_M": M,
            "debate_rounds_R": R,
            "total_llm_calls_K": total_calls,
            "single_agent_p0_pct": round(p0 * 100.0, 2),
            "r0_condorcet_M_acc_pct": round(condorcet_r0 * 100.0, 2),
            "compute_matched_self_consistency_K_acc_pct": round(sc_matched * 100.0, 2),
            "unmatched_vs_single_illusion_gain_pts": round((condorcet_r0 - p0) * 100.0, 2),
        })

    # 2. All-to-all broadcast context-window blowup (L_msg = 400 tokens/msg, 8192-token limit):
    #    Round r prompt per agent has r * M * L_msg tokens; total input tokens across M agents & R rounds
    #    = M * sum_{r=1..R} (r * M * L_msg) = M^2 * L_msg * R * (R + 1) / 2.
    l_msg = 400
    ctx_limit = 8192
    context_rows = []
    for M, R in ((3, 3), (5, 4), (8, 5)):
        final_prompt_tokens = R * M * l_msg
        cumulative_input_tokens = (M * M * l_msg * R * (R + 1)) // 2
        context_rows.append({
            "agents_M": M,
            "rounds_R": R,
            "final_round_prompt_tokens": final_prompt_tokens,
            "exceeds_8k_context": final_prompt_tokens > ctx_limit,
            "cumulative_input_tokens": cumulative_input_tokens,
        })

    return {
        "compute_matched_debate_vs_self_consistency": compute_rows,
        "broadcast_memory_quadratic_blowup": context_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_mas_loophole_metrics()
    report = {
        "problem_id": "ARXC-30040",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "mas_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

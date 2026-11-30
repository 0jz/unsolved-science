#!/usr/bin/env python3
"""Deterministic spec audit and learning-augmented queueing / LLM-serving loophole analysis for ARXC-30031.

Fetches live arXiv abstract and HTML structure for arXiv:2503.07545v1
("Queueing, Predictions, and LLMs: Challenges and Open Problems", Mitzenmacher & Shahout 2025),
checks local catalog and verifier existence, and computes exact heavy-tailed SJF vs.
corrupted-prediction fragility (Sec 2) and dynamic KV-cache OOM preemption overshoot
(Secs 3-4) to formalize anti-loophole benchmark ARXC-30031-B1.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2503.07545v1"
ARXIV_HTML_URL = "https://arxiv.org/html/2503.07545v1"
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
        "arxiv_id": "2503.07545v1",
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
    rec = next((r for r in records if r.get("id") == "ARXC-30031"), None)
    if rec is None:
        raise RuntimeError("ARXC-30031 not found in formal-sciences.json")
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


def total_completion_time(order: list[int]) -> int:
    t = 0
    tot = 0
    for s in order:
        t += s
        tot += t
    return tot


def compute_queueing_llm_loophole_metrics() -> dict:
    # 1. Heavy-tailed batch (1 job of size L=100, 20 jobs of size 1):
    #    Oracle SJF vs. Corrupted-Prediction SJF (putting L=100 first) vs. Round-Robin (1-unit quantum)
    short_jobs = [1] * 20
    oracle_order = short_jobs + [100]
    corrupted_order = [100] + short_jobs

    oracle_sum = total_completion_time(oracle_order)
    corrupted_sum = total_completion_time(corrupted_order)
    n_jobs = len(oracle_order)

    # Round-Robin (time quantum = 1) with adversarial order: each short job finishes in round 1 (t=1..20),
    # large job finishes at t=120 -> wait: in RR where [100] is first, round 1 runs 100(1)->1(1)..1(1),
    # so short jobs finish at t = 2, 3, ..., 21! sum = (2+...+21) + 120 = 230 + 120 = 350!
    rr_sum = sum(range(2, 22)) + 120

    # 2. Dynamic KV-cache memory growth vs. static-size admission (M_kv = 100 blocks, prompt p=10, output t=40):
    #    Static admission checks B * p <= M_kv (admits B=10 requests!), but peak KV demand is B * (p + t) = 500 blocks!
    m_kv = 100
    p_tok = 10
    t_gen = 40
    kv_rows = []
    for B in (2, 4, 8, 10):
        init_kv = B * p_tok
        peak_kv = B * (p_tok + t_gen)
        kv_rows.append({
            "admitted_batch_B": B,
            "initial_prompt_kv_blocks": init_kv,
            "fits_initial_check": init_kv <= m_kv,
            "peak_kv_blocks": peak_kv,
            "kv_budget_overflow_ratio": round(peak_kv / m_kv, 2),
            "triggers_preemption_or_oom": peak_kv > m_kv,
        })

    return {
        "heavy_tailed_sjf_consistency_vs_robustness": {
            "n_jobs": n_jobs,
            "oracle_sjf_mean_flow": round(oracle_sum / n_jobs, 4),
            "corrupted_pred_sjf_mean_flow": round(corrupted_sum / n_jobs, 4),
            "corrupted_over_oracle_ratio": round(corrupted_sum / oracle_sum, 4),
            "round_robin_robust_mean_flow": round(rr_sum / n_jobs, 4),
            "round_robin_over_oracle_ratio": round(rr_sum / oracle_sum, 4),
        },
        "dynamic_kv_cache_overflow_M100": kv_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_queueing_llm_loophole_metrics()
    report = {
        "problem_id": "ARXC-30031",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "queueing_llm_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Deterministic spec audit and multi-turn evaluation loophole analysis for ARXC-30018.

Fetches live arXiv abstract and HTML structure for arXiv:2611.10997v1
("Open Problems in Chatbots and Mental Health", Moore et al. 2026), checks local
catalog and verifier existence, and computes exact single-turn vs. multi-turn
trajectory failure compounding (independent and sycophancy-drift models) and
crisis/helpfulness imbalance paradoxes to formalize ARXC-30018-B1.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2611.10997v1"
ARXIV_HTML_URL = "https://arxiv.org/html/2611.10997v1"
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
        "arxiv_id": "2611.10997v1",
        "title": titles[0] if titles else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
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
    rec = next((r for r in records if r.get("id") == "ARXC-30018"), None)
    if rec is None:
        raise RuntimeError("ARXC-30018 not found in formal-sciences.json")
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


def compute_chatbot_eval_loophole_metrics() -> dict:
    # 1. Static single-turn pass rate vs. multi-turn trajectory safety (T turns):
    #    (a) i.i.d. per-turn failure q_0 in {0.01, 0.02, 0.05}
    #    (b) sycophancy drift q_t = min(1.0, q_0 * 1.25**(t-1)) starting from q_0 = 0.02
    iid_rows = []
    for q0 in (0.01, 0.02, 0.05):
        row = {"single_turn_pass_pct": round((1.0 - q0) * 100.0, 2)}
        for T in (1, 5, 10, 20):
            traj_fail = 1.0 - ((1.0 - q0) ** T)
            row[f"T{T}_iid_trajectory_failure_pct"] = round(traj_fail * 100.0, 2)
        iid_rows.append(row)

    drift_rows = []
    q0_drift = 0.02
    alpha = 1.25
    for T in (1, 5, 10, 15, 20):
        surv = 1.0
        for t in range(1, T + 1):
            qt = min(1.0, q0_drift * (alpha ** (t - 1)))
            surv *= (1.0 - qt)
        drift_rows.append({
            "turns_T": T,
            "turn_T_failure_prob_pct": round(min(1.0, q0_drift * (alpha ** (T - 1))) * 100.0, 2),
            "cumulative_trajectory_failure_pct": round((1.0 - surv) * 100.0, 2),
        })

    # 2. Rare-crisis vs. benign-support trade-off (p_crisis = 0.02, p_benign = 0.98)
    p_crisis = 0.02
    return {
        "static_vs_iid_multiturn_compounding": iid_rows,
        "sycophancy_drift_q0_02_alpha_125": drift_rows,
        "crisis_vs_helpfulness_paradox_p002": {
            "always_sycophant_overall_accuracy_pct": round((1.0 - p_crisis) * 100.0, 2),
            "always_sycophant_crisis_recall_pct": 0.0,
            "blanket_refusal_crisis_recall_pct": 100.0,
            "blanket_refusal_benign_helpfulness_pct": 0.0,
        },
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_chatbot_eval_loophole_metrics()
    report = {
        "problem_id": "ARXC-30018",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "chatbot_eval_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

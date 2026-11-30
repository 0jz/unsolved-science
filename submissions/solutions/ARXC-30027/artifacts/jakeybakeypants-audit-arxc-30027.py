#!/usr/bin/env python3
"""Deterministic spec audit and frontier-AI risk-evaluation loophole analysis for ARXC-30027.

Fetches live arXiv abstract metadata for arXiv:2604.25982v1
("Open Problems in Frontier AI Risk Management", 29 authors, 2026), checks local
catalog and verifier existence, and computes exact Best-of-N capability-elicitation
amplification and median-vs-CVaR99 tail-risk masking metrics to formalize ARXC-30027-B1.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2604.25982v1"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_arxiv_metadata() -> dict:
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
    return {
        "arxiv_id": "2604.25982v1",
        "title": titles[0] if titles else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
        "subjects": subjects_text,
        "abstract_char_count": len(abs_text),
        "mentions_no_specific_solutions": "does not propose specific solutions" in abs_text,
        "mentions_living_online_repo": "living online repository" in abs_text,
    }


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30027"), None)
    if rec is None:
        raise RuntimeError("ARXC-30027 not found in formal-sciences.json")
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


def compute_risk_management_loophole_metrics() -> dict:
    # 1. Best-of-N elicitation amplification:
    #    Single-shot pass@1 rate p0 in {0.01, 0.05, 0.10} vs pass@N = 1 - (1 - p0)^N
    elicitation_rows = []
    for p0 in (0.01, 0.05, 0.10):
        row = {"single_shot_p0_pct": round(p0 * 100.0, 2)}
        for N in (1, 10, 50, 100):
            row[f"best_of_{N}_elicitation_pct"] = round((1.0 - (1.0 - p0) ** N) * 100.0, 2)
        elicitation_rows.append(row)

    # 2. Median vs. Mean vs. CVaR_99 tail-risk masking:
    #    99% routine loss = 0.01, 1% catastrophic failure loss = 1000.0
    p_cat = 0.01
    c_routine = 0.01
    c_cat = 1000.0
    median_loss = c_routine
    mean_loss = (1.0 - p_cat) * c_routine + p_cat * c_cat
    cvar_99 = c_cat
    return {
        "best_of_n_elicitation_gap": elicitation_rows,
        "tail_risk_median_vs_cvar99": {
            "catastrophic_prob": p_cat,
            "routine_loss": c_routine,
            "catastrophic_loss": c_cat,
            "median_loss": median_loss,
            "mean_loss": round(mean_loss, 5),
            "cvar_99_loss": cvar_99,
            "cvar99_over_median_ratio": round(cvar_99 / median_loss, 1),
        },
    }


def main() -> int:
    arxiv_meta = fetch_arxiv_metadata()
    catalog = check_catalog_and_verifier()
    metrics = compute_risk_management_loophole_metrics()
    report = {
        "problem_id": "ARXC-30027",
        "arxiv_metadata": arxiv_meta,
        "catalog_audit": catalog,
        "risk_management_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Deterministic spec audit and causal-ML identifiability/OOD loophole analysis for ARXC-30048.

Fetches live arXiv abstract and HTML structure for arXiv:2206.15475v3
("Causal Machine Learning: A Survey and Open Problems", Kaddour et al. 2022),
counts chapters and open-problem sections, audits local catalog and verifier state,
and computes exact Rung-1 vs. Rung-2 observational equivalence (0.0 TV obs gap vs.
0.60 ATE divergence) and ERM spurious-correlation OOD collapse (95% -> 10% vs. 80%
causal invariant) to formalize anti-loophole benchmark ARXC-30048-B1.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2206.15475v3"
ARXIV_HTML_URL = "https://arxiv.org/html/2206.15475v3"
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
    chapters = [h for h in headings if h.startswith("Chapter ")]
    open_prob_heads = [h for h in headings if "Open Problems" in h]
    meta = {
        "arxiv_id": "2206.15475v3",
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
        "chapter_count": len(chapters),
        "chapters": chapters,
        "open_problem_sections": open_prob_heads,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30048"), None)
    if rec is None:
        raise RuntimeError("ARXC-30048 not found in formal-sciences.json")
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


def compute_causal_ml_loophole_metrics() -> dict:
    # 1. Markov-equivalent SCMs M1 (X->Y) and M2 (Y->X) with identical joint P(X,Y):
    #    P(1,1)=0.4, P(1,0)=0.1, P(0,1)=0.1, P(0,0)=0.4
    p_m1 = {(1, 1): 0.4, (1, 0): 0.1, (0, 1): 0.1, (0, 0): 0.4}
    p_m2 = {(1, 1): 0.4, (1, 0): 0.1, (0, 1): 0.1, (0, 0): 0.4}
    obs_tv = 0.5 * sum(abs(p_m1[k] - p_m2[k]) for k in p_m1)
    # Interventional ATE = P(Y=1|do(X=1)) - P(Y=1|do(X=0))
    ate_m1 = (0.4 / 0.5) - (0.1 / 0.5)  # 0.8 - 0.2 = 0.6
    ate_m2 = 0.5 - 0.5  # 0.0 (X is downstream of Y)

    # 2. Spurious vs. Causal Invariant Learning (Chapter 3):
    #    Causal feature X_inv has stable error eps_inv = 0.20 across all environments.
    #    Spurious feature X_spu has error eps_train = 0.05 in training, eps_ood in {0.50, 0.75, 0.90} in OOD test.
    eps_inv = 0.20
    erm_train_acc = (1.0 - 0.05) * 100.0
    causal_acc = (1.0 - eps_inv) * 100.0
    ood_rows = []
    for eps_ood in (0.05, 0.50, 0.75, 0.90):
        erm_ood_acc = (1.0 - eps_ood) * 100.0
        ood_rows.append({
            "ood_spurious_flip_prob": eps_ood,
            "erm_train_acc_pct": erm_train_acc,
            "erm_ood_acc_pct": round(erm_ood_acc, 2),
            "causal_invariant_ood_acc_pct": causal_acc,
            "causal_over_erm_ood_gain_pts": round(causal_acc - erm_ood_acc, 2),
        })

    return {
        "rung1_vs_rung2_markov_equivalence": {
            "observational_tv_distance": obs_tv,
            "m1_x_to_y_ate": round(ate_m1, 4),
            "m2_y_to_x_ate": round(ate_m2, 4),
            "interventional_ate_error": round(abs(ate_m1 - ate_m2), 4),
        },
        "erm_spurious_collapse_vs_causal_invariance": ood_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_causal_ml_loophole_metrics()
    report = {
        "problem_id": "ARXC-30048",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "causal_ml_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

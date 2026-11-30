#!/usr/bin/env python3
"""Deterministic spec audit and RF link-budget / MAC loophole analysis for ARXC-30030.

Fetches live arXiv abstract and HTML structure for arXiv:2011.03242v1
("Advances and Open Problems in Backscatter Networking", Talla, Smith, Gollakota 2020),
extracts all 10 open problems from Section 3, audits local catalog and verifier state,
and computes exact two-way Friis (1/d^4) vs. active (1/d^2) path loss, direct-carrier
self-interference ratios, and ALOHA MAC throughput bounds to formalize ARXC-30030-B1.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2011.03242v1"
ARXIV_HTML_URL = "https://arxiv.org/html/2011.03242v1"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
C_LIGHT = 299_792_458.0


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
    sec3_idx = paper_html.find("3 Open Problems in Backscatter")
    sec3_sub = paper_html[sec3_idx:] if sec3_idx != -1 else ""
    end_idx = sec3_sub.find("4 Conclusion")
    if end_idx != -1:
        sec3_sub = sec3_sub[:end_idx]
    bolds = re.findall(r'class="ltx_text ltx_font_bold"[^>]*>(.*?)</span>', sec3_sub, re.S)
    ten_problems = [
        " ".join(re.sub(r"<[^>]+>", "", b).split())
        for b in bolds
        if re.match(r"^\d+\.\s+", " ".join(re.sub(r"<[^>]+>", "", b).split()))
    ]

    meta = {
        "arxiv_id": "2011.03242v1",
        "title": titles[0] if titles else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
        "authors": authors,
        "subjects": subjects_text,
        "abstract_char_count": len(abs_text),
    }
    html_info = {
        "html_bytes": len(paper_html),
        "open_problem_count": len(ten_problems),
        "open_problems": ten_problems,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30030"), None)
    if rec is None:
        raise RuntimeError("ARXC-30030 not found in formal-sciences.json")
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


def friis_one_way_loss_db(freq_hz: float, dist_m: float) -> float:
    lam = C_LIGHT / freq_hz
    return 20.0 * math.log10(4.0 * math.pi * dist_m / lam)


def compute_backscatter_loophole_metrics() -> dict:
    # 1. Two-way backscatter path loss (d1 = d2 = d, 6 dB tag modulation/reflection loss, P_tx = +30 dBm)
    #    and self-interference ratio relative to direct source-to-rx link at d_direct = 5 m.
    p_tx_dbm = 30.0
    tag_loss_db = 6.0
    d_direct = 5.0
    link_rows = []
    for freq_mhz, label in ((915.0, "915MHz_ISM"), (2400.0, "2.4GHz_WiFi"), (28000.0, "28GHz_mmWave")):
        freq_hz = freq_mhz * 1e6
        direct_rx_dbm = p_tx_dbm - friis_one_way_loss_db(freq_hz, d_direct)
        for d in (1.0, 10.0, 50.0):
            one_way = friis_one_way_loss_db(freq_hz, d)
            two_way = 2.0 * one_way + tag_loss_db
            rx_tag_dbm = p_tx_dbm - two_way
            si_over_signal_db = direct_rx_dbm - rx_tag_dbm
            link_rows.append({
                "band": label,
                "distance_m": d,
                "one_way_friis_loss_db": round(one_way, 2),
                "two_way_backscatter_loss_db": round(two_way, 2),
                "active_vs_backscatter_model_error_db": round(two_way - one_way, 2),
                "rx_tag_power_dbm": round(rx_tag_dbm, 2),
                "direct_si_to_tag_ratio_db": round(si_over_signal_db, 2),
            })

    # 2. Pure ALOHA MAC efficiency S = G * exp(-2*G)
    aloha_rows = [
        {"offered_load_G": g, "throughput_pct": round(g * math.exp(-2.0 * g) * 100.0, 2)}
        for g in (0.1, 0.5, 1.0, 2.0, 4.0)
    ]

    return {
        "two_way_friis_and_si_ratios": link_rows,
        "pure_aloha_mac_collapse": aloha_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_backscatter_loophole_metrics()
    report = {
        "problem_id": "ARXC-30030",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "backscatter_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

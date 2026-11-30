#!/usr/bin/env python3
"""Deterministic spec audit and robotic anomaly-detection loophole analysis for ARXC-30021.

Fetches live arXiv abstract and HTML structure for arXiv:1809.03565v1
("Open Problems in Robotic Anomaly Detection", Gupta et al. 2018), checks local
catalog and verifier existence, and computes exact high-rate telemetry base-rate
false-alarm PPV collapse (Sec II-A) and smoothing-window vs. motion-overshoot
latency trade-offs (Secs II-B, II-C, III) to formalize ARXC-30021-B1.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/1809.03565v1"
ARXIV_HTML_URL = "https://arxiv.org/html/1809.03565v1"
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
    sec2_problems = [h for h in headings if h.startswith("II-")]
    meta = {
        "arxiv_id": "1809.03565v1",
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
        "sec2_open_problem_count": len(sec2_problems),
        "sec2_open_problems": sec2_problems,
        "headings": headings,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30021"), None)
    if rec is None:
        raise RuntimeError("ARXC-30021 not found in formal-sciences.json")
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


def compute_robotic_ad_loophole_metrics() -> dict:
    # 1. Base-rate false-alarm overload at 50 Hz telemetry (180,000 frames/hr),
    #    fault prevalence p_fault = 1e-4 (18 fault frames/hr), recall = 0.99.
    hz = 50
    frames_per_hr = hz * 3600
    p_fault = 1e-4
    tpr = 0.99
    n_fault = frames_per_hr * p_fault
    n_norm = frames_per_hr * (1.0 - p_fault)

    ppv_rows = []
    for fpr in (0.05, 0.01, 0.001, 0.0001):
        tp = n_fault * tpr
        fp = n_norm * fpr
        ppv = tp / (tp + fp)
        ppv_rows.append({
            "per_frame_fpr": fpr,
            "per_frame_specificity_pct": round((1.0 - fpr) * 100.0, 3),
            "false_alarms_per_hour": round(fp, 2),
            "false_alarms_per_min": round(fp / 60.0, 2),
            "precision_ppv_pct": round(ppv * 100.0, 2),
        })

    # 2. Smoothing-window latency vs. robot travel overshoot at v = 5.0 m/s (50 Hz => 20 ms/frame)
    #    Majority-vote window of size W requires ceil(W/2) anomalous frames => delay = ceil(W/2)/hz sec.
    speed_mps = 5.0
    latency_rows = []
    for W in (1, 10, 25, 50, 100):
        trigger_frames = (W + 1) // 2
        delay_sec = trigger_frames / hz
        overshoot_m = speed_mps * delay_sec
        latency_rows.append({
            "window_frames_W": W,
            "majority_trigger_frames": trigger_frames,
            "detection_delay_ms": round(delay_sec * 1000.0, 1),
            "unmitigated_travel_at_5mps_m": round(overshoot_m, 3),
        })

    return {
        "telemetry_50hz_base_rate_ppv_collapse": ppv_rows,
        "majority_window_latency_vs_5mps_overshoot": latency_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_robotic_ad_loophole_metrics()
    report = {
        "problem_id": "ARXC-30021",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "robotic_ad_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

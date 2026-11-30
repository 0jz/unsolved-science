#!/usr/bin/env python3
"""Deterministic spec audit and cross-chain protocol loophole analysis for ARXC-30015.

Fetches live arXiv abstract and HTML structure for arXiv:2101.12412v1
("Open problems in cross-chain protocols", Eizinger et al. 2021), checks local
catalog and verifier existence, and computes exact Cox-Ross-Rubinstein (CRR)
HTLC American-option values (Sec 5.2), fee-spike pre-signed refund deficits (Sec 3.2),
and parallel-HTLC capital-lockup asymmetry (Sec 5.1) to formalize ARXC-30015-B1.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2101.12412v1"
ARXIV_HTML_URL = "https://arxiv.org/html/2101.12412v1"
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
        "arxiv_id": "2101.12412v1",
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
    rec = next((r for r in records if r.get("id") == "ARXC-30015"), None)
    if rec is None:
        raise RuntimeError("ARXC-30015 not found in formal-sciences.json")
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
        "catalog_impact_rank": rec.get("impact_rank"),
    }


def crr_american_call_pct(sigma_annual: float, hours: float, steps: int = 100) -> float:
    """Exact N-step CRR binomial lattice value (% of notional) for zero-rate ATM option."""
    if sigma_annual == 0.0:
        return 0.0
    T = hours / (365.0 * 24.0)
    dt = T / steps
    u = math.exp(sigma_annual * math.sqrt(dt))
    d = 1.0 / u
    p = (1.0 - d) / (u - d)  # r = 0
    # Terminal payoffs max(S_T - 1, 0) backward-inducted for American exercise
    vals = [max(0.0, (u ** (steps - j)) * (d ** j) - 1.0) for j in range(steps + 1)]
    for step in range(steps - 1, -1, -1):
        new_vals = []
        for j in range(step + 1):
            hold = p * vals[j] + (1.0 - p) * vals[j + 1]
            spot = (u ** (step - j)) * (d ** j)
            exercise = max(0.0, spot - 1.0)
            new_vals.append(max(hold, exercise))
        vals = new_vals
    return vals[0] * 100.0


def compute_cross_chain_loophole_metrics() -> dict:
    # 1. Section 5.2 HTLC Free American Option: zero-volatility assumption vs realistic crypto vol
    option_rows = []
    for hours in (1.0, 6.0, 24.0, 48.0):
        option_rows.append({
            "timelock_hours": hours,
            "zero_vol_assumed_pct": 0.0,
            "sigma_0_60_free_option_pct": round(crr_american_call_pct(0.60, hours), 4),
            "sigma_1_00_free_option_pct": round(crr_american_call_pct(1.00, hours), 4),
            "sigma_1_50_free_option_pct": round(crr_american_call_pct(1.50, hours), 4),
        })

    # 2. Section 3.2 Pre-signed refund tx fee-spike deficit (vsize=250 vB, signed at 10 sat/vB)
    vsize = 250
    signed_rate = 10
    signed_fee_sat = vsize * signed_rate
    fee_spike_rows = []
    for mempool_rate in (10, 25, 50, 100, 200):
        req_fee_sat = vsize * mempool_rate
        fee_spike_rows.append({
            "mempool_sat_per_vb": mempool_rate,
            "presigned_fee_sat": signed_fee_sat,
            "required_fee_sat": req_fee_sat,
            "fee_deficit_sat": max(0, req_fee_sat - signed_fee_sat),
            "stuck_before_expiry": mempool_rate > signed_rate,
        })

    # 3. Section 5.1 Draining / liquidity-lockup asymmetry (m=10 parallel swaps, notional=1.0 each)
    #    Attacker triggers m responder HTLCs before aborting (Alice locks 10.0 for 24h; attacker commits 0.0).
    return {
        "sec5_2_htlc_free_american_option": option_rows,
        "sec3_2_presigned_refund_fee_spikes": fee_spike_rows,
        "sec5_1_draining_asymmetry_m10": {
            "parallel_swaps_m": 10,
            "responder_locked_notional": 10.0,
            "initiator_locked_capital_on_abort": 0.0,
            "capital_lockup_asymmetry_ratio": "infinite_unbounded",
        },
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_cross_chain_loophole_metrics()
    report = {
        "problem_id": "ARXC-30015",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "cross_chain_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

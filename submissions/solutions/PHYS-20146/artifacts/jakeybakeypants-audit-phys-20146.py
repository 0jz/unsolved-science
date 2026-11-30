#!/usr/bin/env python3
"""Live metadata and ambient-backscatter link-budget loophole audit for PHYS-20146.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.23919/jcc.2021.02.016 (with
   polite User-Agent and 429 backoff).
2. Computes exact 2.4 GHz Friis two-hop ambient backscatter link budgets across
   tag-to-reader distances d_TR in {1, 3, 6, 12} m and source-to-tag d_ST in {3, 8, 15} m,
   comparing naive linear-EH + ideal-SIC rate against realistic CMOS rectifier
   turn-on threshold (-18 dBm) + imperfect direct-link SIC (-40 dB residual).
"""
from __future__ import annotations

import json
import math
import pathlib
import time
import urllib.error
import urllib.request

DOI = "10.23919/jcc.2021.02.016"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json(url: str) -> dict:
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=20) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt < 3:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Failed to fetch {url}")


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def friis_gain(d_m: float, freq_hz: float = 2.4e9) -> float:
    lam = 299792458.0 / freq_hz
    return (lam / (4.0 * math.pi * max(d_m, 0.1))) ** 2


def mw_to_dbm(p_mw: float) -> float:
    return 10.0 * math.log10(max(p_mw, 1e-30))


def run_backscatter_loophole_audit() -> dict:
    # Ambient source: 1 W (30 dBm) at 2.4 GHz, BW = 1 MHz, thermal noise N0*B = -114 dBm + 6 dB NF = -108 dBm
    p_tx_mw = 1000.0
    bw_hz = 1.0e6
    noise_mw = 10.0 ** (-108.0 / 10.0)
    delta_gamma2 = 0.25  # BPSK load modulation |Gamma_1 - Gamma_0|^2 / 4
    p_sens_dbm = -18.0   # realistic CMOS RF rectifier cold-start sensitivity
    p_sens_mw = 10.0 ** (p_sens_dbm / 10.0)
    sic_residual = 10.0 ** (-40.0 / 10.0)  # -40 dB direct-link self-interference suppression
    d_sr_m = 15.0  # source-to-reader direct distance

    p_direct_mw = p_tx_mw * friis_gain(d_sr_m)
    p_direct_dbm = mw_to_dbm(p_direct_mw)

    cases = []
    for d_st_m in (2.0, 5.0, 12.0):
        p_tag_in_mw = p_tx_mw * friis_gain(d_st_m)
        p_tag_in_dbm = mw_to_dbm(p_tag_in_mw)
        tag_awake = p_tag_in_mw >= p_sens_mw

        for d_tr_m in (1.0, 4.0, 10.0):
            # Two-hop backscattered signal at reader
            p_bs_mw = p_tag_in_mw * delta_gamma2 * friis_gain(d_tr_m)
            p_bs_dbm = mw_to_dbm(p_bs_mw)
            direct_to_bs_db = p_direct_dbm - p_bs_dbm

            # Naive model: linear EH (always active, ignores -18 dBm threshold) + perfect direct-link SIC
            snr_naive = p_bs_mw / noise_mw
            cap_naive_kbps = (bw_hz * math.log2(1.0 + snr_naive)) / 1e3

            # Realistic model: rectifier cutoff + -40 dB SIC residual interference
            if not tag_awake:
                cap_real_kbps = 0.0
                sinr_real_db = -999.0
            else:
                sinr_real = p_bs_mw / (noise_mw + sic_residual * p_direct_mw)
                sinr_real_db = 10.0 * math.log10(max(sinr_real, 1e-30))
                cap_real_kbps = (bw_hz * math.log2(1.0 + sinr_real)) / 1e3

            cases.append({
                "d_ST_m": d_st_m,
                "d_TR_m": d_tr_m,
                "tag_rx_power_dBm": round(p_tag_in_dbm, 2),
                "tag_meets_-18dBm_rectifier_floor": tag_awake,
                "backscatter_rx_power_dBm": round(p_bs_dbm, 2),
                "direct_to_backscatter_SIR_inv_dB": round(direct_to_bs_db, 2),
                "naive_linearEH_idealSIC_kbps": round(cap_naive_kbps, 2),
                "realistic_rectifier_-40dBSIC_kbps": round(cap_real_kbps, 2),
                "realistic_SINR_dB": round(sinr_real_db, 2) if tag_awake else None,
                "naive_overclaim_factor": (
                    "inf (dead tag)" if cap_real_kbps == 0.0 else round(cap_naive_kbps / cap_real_kbps, 2)
                ),
            })

    return {
        "rf_params": {
            "freq_GHz": 2.4,
            "ambient_tx_dBm": 30.0,
            "d_SR_direct_m": d_sr_m,
            "direct_rx_power_dBm": round(p_direct_dbm, 2),
            "rectifier_cold_start_dBm": p_sens_dbm,
            "sic_residual_dB": -40.0,
        },
        "link_budget_cases": cases,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    bs_audit = run_backscatter_loophole_audit()

    report = {
        "problem_id": "PHYS-20146",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "pages": cr.get("page"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "abstract_is_review_plus_open_problems": "reviews the current studies" in abstract.lower() and "open problems" in abstract.lower(),
        "backscatter_loophole_check": bs_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20146-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

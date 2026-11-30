#!/usr/bin/env python3
"""Reproducible spec-audit script for PHYS-20113 (zero external dependencies).

1. Queries Crossref and OpenAlex live for DOI 10.1016/j.dsp.2021.103117
   to verify the source is a 2021/2022 review of stochastic reaction-diffusion
   molecular communication systems rather than a falsifiable problem spec.
2. Evaluates a deterministic 3D absorbing-sphere molecular-communication OOK
   channel (d=10 um, R_rx=2 um, D=100 um^2/s, N_tx=2000 molecules) across
   symbol intervals Ts in {0.1, 0.2, 0.5, 2.0} s and ISI truncation depths
   L_isi in {0, 50}, demonstrating how omitting ISI history or symbol-rate
   constraints trivially games BER / throughput claims.
"""
from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request

DOI = "10.1016/j.dsp.2021.103117"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=15) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_metadata() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(DOI)}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in cr.get("author", [])
    ]
    return {
        "title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "article_number": cr.get("article-number") or cr.get("page"),
        "published_date_parts": (
            (cr.get("published-print") or cr.get("issued") or {}).get("date-parts") or [[]]
        )[0],
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "oa_url": oa.get("open_access", {}).get("oa_url"),
    }


def capture_cdf(t: float, d_um: float = 10.0, r_rx_um: float = 2.0, diff_um2s: float = 100.0) -> float:
    if t <= 0.0:
        return 0.0
    return (r_rx_um / d_um) * math.erfc((d_um - r_rx_um) / math.sqrt(4.0 * diff_um2s * t))


def poisson_sf_ge(lam: float, k_min: int) -> float:
    """Exact P(Poisson(lam) >= k_min) for moderate lam."""
    if k_min <= 0:
        return 1.0
    cdf = 0.0
    term = math.exp(-lam)
    for k in range(k_min):
        cdf += term
        term *= lam / (k + 1)
    return max(0.0, min(1.0, 1.0 - cdf))


def ook_ber_audit(ts_s: float, l_isi: int, n_tx: int = 2000) -> dict:
    p_curr = capture_cdf(ts_s)
    p_isi = [
        capture_cdf((k + 1) * ts_s) - capture_cdf(k * ts_s)
        for k in range(1, l_isi + 1)
    ]
    lam_sig = n_tx * p_curr
    # Mean-field ISI approximation for prior equiprobable OOK bits (P=0.5)
    lam_isi_mean = 0.5 * n_tx * sum(p_isi)
    lam0 = lam_isi_mean
    lam1 = lam_sig + lam_isi_mean

    # Optimal Poisson log-likelihood threshold k*
    if lam1 > lam0 and lam0 > 0.0:
        k_star = max(1, math.ceil((lam1 - lam0) / math.log(lam1 / lam0)))
    elif lam1 > 0.0 and lam0 == 0.0:
        k_star = 1
    else:
        k_star = 1

    p_fa = poisson_sf_ge(lam0, k_star) if lam0 > 0.0 else 0.0
    p_md = 1.0 - poisson_sf_ge(lam1, k_star)
    ber = 0.5 * (p_fa + p_md)
    return {
        "Ts_s": ts_s,
        "bitrate_bps": round(1.0 / ts_s, 3),
        "L_isi": l_isi,
        "lam_signal": round(lam_sig, 3),
        "lam_isi_mean": round(lam_isi_mean, 3),
        "optimal_threshold_k": k_star,
        "BER": round(ber, 6),
    }


def main() -> None:
    meta = audit_metadata()
    print("METADATA:", json.dumps(meta, indent=2))
    rows = []
    for ts in (0.1, 0.2, 0.5, 2.0):
        for l_isi in (0, 50):
            rows.append(ook_ber_audit(ts, l_isi))
    print("MC_CHANNEL_AUDIT:", json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()

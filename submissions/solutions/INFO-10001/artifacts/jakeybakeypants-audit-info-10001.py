#!/usr/bin/env python3
"""Reproducible specification & information-theoretic baseline audit for INFO-10001.

Zero external dependencies (Python 3.12 stdlib only).
Checks repository verifier state, computes exact cut-set vs. achievable-rate gaps
on canonical wireless relay/diamond networks, and queries Crossref/arXiv live.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def check_repo_state() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    data = json.loads(shard_path.read_text(encoding="utf-8"))
    probs = data if isinstance(data, list) else data.get("problems", [])
    entry = next(p for p in probs if p.get("id") == "INFO-10001")
    verifier_rel = entry["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()
    return {
        "problem_id": entry["id"],
        "title": entry["title"],
        "tier": entry["verification"]["tier"],
        "adapter": entry["verification"]["adapter"],
        "verifier_repo": verifier_rel,
        "verifier_exists": verifier_exists,
        "source_count": len(entry.get("sources", [])),
    }


def c_awgn(snr: float) -> float:
    return 0.5 * math.log2(1.0 + snr)


def gaussian_relay_bounds(
    g_sr: float, g_sd: float, g_rd: float, p_s: float = 10.0, p_r: float = 10.0
) -> dict:
    """Compute exact real-Gaussian relay channel Cut-Set, DF, and CF bounds (bits/use)."""
    steps = 2000
    cut_set_best = 0.0
    cut_set_rho = 0.0
    df_best = 0.0
    df_rho = 0.0

    for i in range(steps + 1):
        rho = i / steps
        one_minus_rho2 = max(0.0, 1.0 - rho * rho)
        # Cut-set bound: max_rho min(I(X_S; Y_R, Y_D | X_R), I(X_S, X_R; Y_D))
        bc_cut = c_awgn((g_sr**2 + g_sd**2) * p_s * one_minus_rho2)
        mac_cut = c_awgn(
            g_sd**2 * p_s + g_rd**2 * p_r + 2.0 * rho * g_sd * g_rd * math.sqrt(p_s * p_r)
        )
        cs_val = min(bc_cut, mac_cut)
        if cs_val > cut_set_best:
            cut_set_best = cs_val
            cut_set_rho = rho

        # Decode-and-Forward (Cover-El Gamal 1979): max_rho min(I(X_S; Y_R | X_R), I(X_S, X_R; Y_D))
        df_hop1 = c_awgn(g_sr**2 * p_s * one_minus_rho2)
        df_val = min(df_hop1, mac_cut)
        if df_val > df_best:
            df_best = df_val
            df_rho = rho

    # Compress-and-Forward (Cover-El Gamal 1979, Gaussian quantization noise optimization)
    # Maximize 0.5 * log2(1 + g_sd^2*p_s + g_sr^2*p_s/(1 + sigma_q^2))
    # subject to 0.5 * log2(1 + (g_sr^2*p_s + g_sd^2*p_s + 1)/(...)) -> exact closed-form:
    # For independent X_S, X_R: R_CF = 0.5 * log2(1 + g_sd^2*p_s + (g_sr^2*p_s * g_rd^2*p_r) / (1 + (g_sr^2 + g_sd^2)*p_s + g_rd^2*p_r))
    num = g_sr**2 * p_s * g_rd**2 * p_r
    den = 1.0 + (g_sr**2 + g_sd**2) * p_s + g_rd**2 * p_r
    cf_val = c_awgn(g_sd**2 * p_s + num / den)
    best_ach = max(df_best, cf_val)

    return {
        "params": {"g_sr": g_sr, "g_sd": g_sd, "g_rd": g_rd, "P_S": p_s, "P_R": p_r},
        "cut_set_upper_bits": round(cut_set_best, 6),
        "cut_set_rho_opt": round(cut_set_rho, 4),
        "decode_forward_bits": round(df_best, 6),
        "df_rho_opt": round(df_rho, 4),
        "compress_forward_bits": round(cf_val, 6),
        "best_inner_bits": round(best_ach, 6),
        "open_capacity_gap_bits": round(cut_set_best - best_ach, 6),
        "relative_gap_pct": round(100.0 * (cut_set_best - best_ach) / cut_set_best, 3),
    }


def diamond_network_gap(snr_sr: float = 10.0, snr_rd: float = 10.0) -> dict:
    """Symmetric 2-relay Gaussian diamond network (Schein-Gallager 2000 / ADT 2011)."""
    # Orthogonal BC cut: S -> {R1, R2} has rate 2 * C(snr_sr) (orthogonal) or C(2*snr_sr) (coherent/shared)
    # Using classic Schein-Gallager broadcast-from-S with shared channel Y_i = g*X_S + Z_i, then coherent MAC to D:
    # Cut S -> {R1, R2}: 0.5 * log2(1 + 2 * snr_sr)
    # Cut {R1, R2} -> D (with max coherent combining): 0.5 * log2(1 + 4 * snr_rd)
    # Individual relay cuts S->R1 + R2->D: C(snr_sr) + C(snr_rd)
    cs_s = c_awgn(2.0 * snr_sr)
    cs_d = c_awgn(4.0 * snr_rd)
    cs_cross = c_awgn(snr_sr) + c_awgn(snr_rd)
    cut_set = min(cs_s, cs_d, cs_cross)
    # QMF / Noisy Network Coding achieves within 1.0 bit of cut-set for 2 relays (NNC gap <= 1 + 0.5*log2(2) = 1.5 bits)
    df_rate = min(c_awgn(snr_sr), cs_d)
    return {
        "snr_sr": snr_sr,
        "snr_rd": snr_rd,
        "cut_set_bits": round(cut_set, 6),
        "df_bits": round(df_rate, 6),
        "df_vs_cut_set_gap_bits": round(cut_set - df_rate, 6),
    }


def fetch_crossref(dois: list[str]) -> list[dict]:
    results = []
    for doi in dois:
        url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=10) as resp:
                msg = json.loads(resp.read().decode("utf-8"))["message"]
            title = (msg.get("title") or [""])[0]
            year = (
                msg.get("published-print", {}).get("date-parts", [[None]])[0][0]
                or msg.get("published-online", {}).get("date-parts", [[None]])[0][0]
            )
            results.append(
                {
                    "doi": doi,
                    "status": "ok",
                    "title": title,
                    "year": year,
                    "is_referenced_by_count": msg.get("is-referenced-by-count"),
                }
            )
        except Exception as exc:
            results.append({"doi": doi, "status": f"error: {exc}"})
    return results


def fetch_arxiv(query: str, max_results: int = 3) -> list[dict]:
    url = (
        "https://export.arxiv.org/api/query?"
        + urllib.parse.urlencode({"search_query": query, "start": 0, "max_results": max_results})
    )
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            xml_bytes = resp.read()
        root = ET.fromstring(xml_bytes)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        out = []
        for entry in root.findall("atom:entry", ns):
            arxiv_id = (entry.findtext("atom:id", "", ns) or "").strip()
            title = " ".join((entry.findtext("atom:title", "", ns) or "").split())
            published = (entry.findtext("atom:published", "", ns) or "")[:10]
            out.append({"id": arxiv_id, "published": published, "title": title})
        return out
    except Exception as exc:
        return [{"status": f"error: {exc}"}]


def main() -> None:
    crossref = fetch_crossref(
        [
            "10.1109/TIT.1979.1056084",  # Cover & El Gamal 1979 (Relay channel)
            "10.1109/18.825799",        # Gupta & Kumar 2000 (Capacity of wireless networks)
            "10.1109/TIT.2007.905002",  # Ozgur, Leveque, Tse 2007 (Hierarchical cooperation)
        ]
    )
    report = {
        "repo_check": check_repo_state(),
        "gaussian_relay_open_gap_instances": [
            gaussian_relay_bounds(g_sr=1.0, g_sd=1.0, g_rd=1.0, p_s=10.0, p_r=10.0),
            gaussian_relay_bounds(g_sr=1.5, g_sd=1.0, g_rd=1.5, p_s=10.0, p_r=10.0),
            gaussian_relay_bounds(g_sr=0.8, g_sd=1.0, g_rd=2.0, p_s=20.0, p_r=20.0),
        ],
        "diamond_network_gap": diamond_network_gap(snr_sr=10.0, snr_rd=10.0),
        "crossref_literature": crossref,
        "arxiv_recent": fetch_arxiv('all:"relay channel" AND all:"capacity" AND cat:cs.IT', max_results=3),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

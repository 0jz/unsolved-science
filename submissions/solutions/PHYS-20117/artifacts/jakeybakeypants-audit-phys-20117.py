#!/usr/bin/env python3
"""Reproducible spec-audit script for PHYS-20117 (zero external dependencies).

1. Queries Crossref and OpenAlex live for DOI 10.18280/rces.090205 to confirm
   the source is an 8-page comparative LPWAN technology-selection review
   (LoRa, SigFox, NB-IoT, Weightless) rather than a formal theorem or benchmark.
2. Evaluates a deterministic LoRaWAN pure-ALOHA scalability & energy-per-bit
   audit (BW=125 kHz, CR=4/5, 20-byte payload, 14 dBm TX, P_tx=120 mW) across
   SF in {7, 9, 12} and N_nodes in {100, 1000, 5000} at 1 pkt/hour/node,
   showing that "best LPWAN configuration" flips between range/sensitivity
   and PDR/energy-per-delivered-bit unless scenario constraints are fixed.
"""
from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request

DOI = "10.18280/rces.090205"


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
        "issue": cr.get("issue"),
        "pages": cr.get("page"),
        "year": (cr.get("issued", {}).get("date-parts") or [[None]])[0][0],
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "oa_url": oa.get("open_access", {}).get("oa_url"),
    }


def lora_time_on_air_s(sf: int, pl_bytes: int = 20, bw_hz: float = 125000.0, cr: int = 1) -> float:
    """Semtech SX1276 standard LoRa Time-on-Air formula (seconds)."""
    t_sym = (2 ** sf) / bw_hz
    de = 1 if (sf >= 11 and bw_hz == 125000.0) else 0
    h = 0  # explicit header
    n_preamble = 8
    t_preamble = (n_preamble + 4.25) * t_sym
    num = 8 * pl_bytes - 4 * sf + 28 + 16 - 20 * h
    den = 4 * (sf - 2 * de)
    payload_symb_nb = 8 + max(math.ceil(num / den) * (cr + 4), 0)
    t_payload = payload_symb_nb * t_sym
    return t_preamble + t_payload


def lpwan_scalability_audit() -> list[dict]:
    # Typical SX1276 sensitivity (dBm) at 125 kHz
    sens_dbm = {7: -123.0, 9: -129.0, 12: -137.0}
    tx_power_w = 0.120  # 120 mW DC draw at +14 dBm RF
    pl_bits = 20 * 8
    rows = []
    for sf in (7, 9, 12):
        toa = lora_time_on_air_s(sf)
        for n_nodes in (100, 1000, 5000):
            # 1 packet/hour per node across 3 EU868 channels -> rate per channel
            lam_per_ch = (n_nodes / 3.0) / 3600.0
            g = lam_per_ch * toa
            pdr = math.exp(-2.0 * g)  # pure-ALOHA co-SF collision bound
            e_per_delivered_bit_mj = (tx_power_w * toa * 1000.0) / (pl_bits * pdr)
            rows.append({
                "SF": sf,
                "sensitivity_dBm": sens_dbm[sf],
                "ToA_ms": round(toa * 1000.0, 2),
                "N_nodes": n_nodes,
                "offered_load_G": round(g, 5),
                "ALOHA_PDR": round(pdr, 4),
                "energy_per_delivered_bit_mJ": round(e_per_delivered_bit_mj, 4),
            })
    return rows


def main() -> None:
    meta = audit_metadata()
    print("METADATA:", json.dumps(meta, indent=2))
    print("LPWAN_AUDIT:", json.dumps(lpwan_scalability_audit(), indent=2))


if __name__ == "__main__":
    main()

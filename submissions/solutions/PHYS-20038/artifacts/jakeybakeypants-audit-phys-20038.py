#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20038 (IoT pedestrian safety).

1. Queries live Crossref and OpenAlex APIs for the target review article
   (Future Generation Computer Systems 2022, DOI 10.1016/j.future.2022.03.036)
   to verify exact metadata, document type, and citation counts.
2. Runs exact kinematic stopping-distance and Bayesian alert-fatigue checks
   exposing two specification loopholes in IoT/V2P pedestrian safety:
   (a) End-to-end latency omission (urban vehicle v = 50 km/h = 13.8889 m/s,
       g = 9.81 m/s^2, dry mu = 0.70 -> d_brake = 14.04 m, wet mu = 0.40 ->
       d_brake = 24.58 m):
       - Ideal 0-latency dry braking: 14.04 m.
       - Edge AEB (0.20 s latency): 16.82 m.
       - Cloud IoT alert + human driver (1.2 s network/cloud + 1.0 s reaction
         = 2.2 s): 44.60 m dry (3.18x longer) / 55.14 m wet—traveling 30.56 m
         before braking even initiates!
   (b) Alert-fatigue / base-rate loophole: at crosswalk conflict base rate
       1e-3, a 99%-recall / 5%-FPR detector has PPV = 1.94% (98.06% nuisance
       alerts), rendering recall-only specs unusable in real deployments.
"""

from __future__ import annotations

import json
import urllib.error
import urllib.parse
import urllib.request


def fetch_crossref_doi(doi: str) -> dict:
    encoded = urllib.parse.quote(doi, safe="")
    url = f"https://api.crossref.org/works/{encoded}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            msg = json.loads(resp.read().decode("utf-8"))["message"]
        return {
            "doi": msg.get("DOI"),
            "year": (msg.get("issued", {}).get("date-parts") or [[None]])[0][0],
            "journal": (msg.get("container-title") or [""])[0],
            "cited_by_crossref": msg.get("is-referenced-by-count"),
            "title": (msg.get("title") or [""])[0],
        }
    except urllib.error.HTTPError as exc:
        return {"doi": doi, "status": f"http_{exc.code}"}


def fetch_openalex_doi(doi: str) -> dict:
    url = f"https://api.openalex.org/works/https://doi.org/{urllib.parse.quote(doi, safe='')}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        msg = json.loads(resp.read().decode("utf-8"))
    src = (msg.get("primary_location") or {}).get("source") or {}
    return {
        "openalex_id": msg.get("id"),
        "type": msg.get("type"),
        "year": msg.get("publication_year"),
        "journal": src.get("display_name"),
        "cited_by_openalex": msg.get("cited_by_count"),
        "title": msg.get("title"),
    }


def main() -> None:
    doi = "10.1016/j.future.2022.03.036"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. EXACT V2P KINEMATIC LATENCY & ALERT-FATIGUE CHECKS ===")
    v_ms = 50.0 / 3.6  # 13.8889 m/s
    g = 9.81
    d_brake_dry = (v_ms ** 2) / (2.0 * 0.70 * g)
    d_brake_wet = (v_ms ** 2) / (2.0 * 0.40 * g)

    t_edge = 0.20   # s
    t_cloud_human = 1.20 + 1.00  # 2.20 s

    d_stop_dry_edge = v_ms * t_edge + d_brake_dry
    d_stop_dry_cloud = v_ms * t_cloud_human + d_brake_dry
    d_stop_wet_cloud = v_ms * t_cloud_human + d_brake_wet
    latency_dist_cloud = v_ms * t_cloud_human
    dry_ratio = d_stop_dry_cloud / d_brake_dry

    # Bayesian PPV at base rate p = 1e-3, TPR = 0.99, FPR = 0.05
    p_base, tpr, fpr = 1.0e-3, 0.99, 0.05
    ppv = (p_base * tpr) / (p_base * tpr + (1.0 - p_base) * fpr)
    false_alert_share = 1.0 - ppv

    print(f"v=50 km/h ({v_ms:.4f} m/s): d_brake(dry)={d_brake_dry:.2f} m, edge(0.2s)={d_stop_dry_edge:.2f} m, cloud+human(2.2s)={d_stop_dry_cloud:.2f} m ({dry_ratio:.2f}x!)")
    print(f"Wet asphalt (mu=0.40) cloud+human(2.2s): {d_stop_wet_cloud:.2f} m (pre-brake distance={latency_dist_cloud:.2f} m)")
    print(f"Base-rate PPV (p=1e-3, TPR=99%, FPR=5%): PPV={100*ppv:.2f}% ({100*false_alert_share:.2f}% nuisance alerts!)")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "v_ms": round(v_ms, 4),
        "d_brake_dry_m": round(d_brake_dry, 4),
        "d_brake_wet_m": round(d_brake_wet, 4),
        "d_stop_dry_edge_0_2s_m": round(d_stop_dry_edge, 4),
        "d_stop_dry_cloud_2_2s_m": round(d_stop_dry_cloud, 4),
        "d_stop_wet_cloud_2_2s_m": round(d_stop_wet_cloud, 4),
        "cloud_vs_ideal_dry_ratio": round(dry_ratio, 4),
        "ppv_at_fpr_5pct_pct": round(100.0 * ppv, 4),
        "nuisance_alert_share_pct": round(100.0 * false_alert_share, 4),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

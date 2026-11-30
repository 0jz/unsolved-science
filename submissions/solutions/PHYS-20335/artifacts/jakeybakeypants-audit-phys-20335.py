#!/usr/bin/env python3
"""Live specification audit script for PHYS-20335 (Zenodo preprint 18237090).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Zenodo REST API (records/18237090) for provenance, preprint subtype, description & PDF metadata.
  2. OpenAlex REST API (doi:10.5281/zenodo.18237090) for publication type, citations & topics.
  3. Deterministic Euler-AISC/LRFD structural column buckling & Hasofer-Lind reliability audit.
"""

from __future__ import annotations

import json
import math
import re
import time
import urllib.error
import urllib.request
from pathlib import Path

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json(url: str, timeout: int = 20) -> dict:
    for attempt in range(3):
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code in (429, 503) and attempt < 2:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Failed to fetch {url}")


def audit_zenodo_and_openalex() -> dict:
    zen = fetch_json("https://zenodo.org/api/records/18237090")
    meta = zen.get("metadata", {})
    desc_html = meta.get("description") or ""
    desc_plain = re.sub(r"<[^>]+>", " ", desc_html)
    desc_plain = re.sub(r"\s+", " ", desc_plain).strip()
    mageed_mentions = len(re.findall(r"\bMageed\b", desc_plain))
    files = [{"key": f.get("key"), "size_bytes": f.get("size")} for f in zen.get("files", [])]

    oa = fetch_json("https://api.openalex.org/works/https://doi.org/10.5281/zenodo.18237090")
    return {
        "zenodo_record_id": 18237090,
        "zenodo_title": meta.get("title"),
        "zenodo_resource_type": meta.get("resource_type"),
        "zenodo_creators": [c.get("name") for c in meta.get("creators", [])],
        "zenodo_publication_date": meta.get("publication_date"),
        "zenodo_description_chars": len(desc_plain),
        "zenodo_mageed_self_mentions_in_abstract": mageed_mentions,
        "zenodo_files": files,
        "openalex_id": oa.get("id"),
        "openalex_type": oa.get("type"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_topics": [t.get("display_name") for t in oa.get("topics", [])[:3]],
    }


def compute_structural_lrfd_baseline() -> list[dict]:
    """Deterministic AISC 360 flexural buckling & FORM reliability index beta for ASTM A992 steel."""
    e_mpa = 200_000.0
    fy_mpa = 345.0
    phi_c = 0.90
    slenderness_limit = 4.71 * math.sqrt(e_mpa / fy_mpa)  # ~113.4

    # Log-normal FORM reliability index beta = ln((R_mean / Q_mean) * sqrt((1+V_Q^2)/(1+V_R^2))) / sqrt(ln((1+V_R^2)*(1+V_Q^2)))
    v_r = 0.13  # resistance COV for steel columns
    v_q = 0.19  # combined dead+live load COV
    phi_factor = 0.90
    gamma_eff = 1.40  # effective load factor (~1.2D + 1.6L weighted)
    bias_r = 1.10     # mean/nominal steel strength bias
    bias_q = 0.92     # mean/nominal load bias

    rows = []
    for kl_r in (20.0, 60.0, 100.0, 140.0):
        f_e = (math.pi ** 2) * e_mpa / (kl_r ** 2)
        if kl_r <= slenderness_limit:
            f_cr = (0.658 ** (fy_mpa / f_e)) * fy_mpa
            regime = "inelastic_buckling"
        else:
            f_cr = 0.877 * f_e
            regime = "elastic_euler_buckling"

        # Design at phi_c * R_n = gamma_eff * Q_n -> R_mean / Q_mean = (bias_r / bias_q) * (gamma_eff / phi_factor)
        r_over_q_mean = (bias_r / bias_q) * (gamma_eff / phi_factor)
        beta = math.log(r_over_q_mean * math.sqrt((1.0 + v_q * v_q) / (1.0 + v_r * v_r))) / math.sqrt(
            math.log((1.0 + v_r * v_r) * (1.0 + v_q * v_q))
        )
        rows.append({
            "slenderness_KL_r": kl_r,
            "euler_stress_Fe_MPa": round(f_e, 2),
            "aisc_critical_stress_Fcr_MPa": round(f_cr, 2),
            "lrfd_design_stress_phiFcr_MPa": round(phi_c * f_cr, 2),
            "regime": regime,
            "hasofer_lind_beta": round(beta, 3),
        })
    return rows


def main() -> int:
    provenance = audit_zenodo_and_openalex()
    lrfd = compute_structural_lrfd_baseline()

    if provenance["openalex_type"] != "preprint":
        raise RuntimeError("Unexpected OpenAlex type.")

    summary = {
        "problem_id": "PHYS-20335",
        "provenance_audit": provenance,
        "structural_lrfd_buckling_baseline": lrfd,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-phys-20335-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

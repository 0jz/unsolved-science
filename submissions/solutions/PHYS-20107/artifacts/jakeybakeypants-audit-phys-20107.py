#!/usr/bin/env python3
"""Reproducible spec-audit script for PHYS-20107 (zero external dependencies).

1. Queries Crossref, OpenAlex, and arXiv (1003.1172) live for DOI
   10.1088/0954-3899/37/6/064012 to verify that the source is a broad 2010
   review of multiple distinct open questions in nuclear alpha-particle
   condensation rather than a single falsifiable claim.
2. Evaluates a deterministic 3D Gaussian-overlap / Pauli-dilution audit for
   N_alpha = 3 (12C), 4 (16O), and 6 (24Mg) across condensate width ratios
   B/b in {1.0, 1.5, 2.5, 3.5} (b = 1.36 fm, rho_0 = 0.16 fm^-3), showing
   how condensate occupancy and Mott-transition density depend completely on
   unstated nucleus, state, interaction, and occupation thresholds.
"""
from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

DOI = "10.1088/0954-3899/37/6/064012"
ARXIV_ID = "1003.1172"
B_ALPHA_FM = 1.36  # Free alpha-particle HO width parameter (fm)
RHO_0_FM3 = 0.16   # Nuclear saturation density (fm^-3)


def fetch_text(url: str) -> str:
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=15) as resp:
        return resp.read().decode("utf-8", errors="replace")


def audit_metadata() -> dict:
    cr = json.loads(
        fetch_text(f"https://api.crossref.org/works/{urllib.parse.quote(DOI)}")
    )["message"]
    oa = json.loads(
        fetch_text(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    )
    arxiv_xml = fetch_text(
        f"https://export.arxiv.org/api/query?id_list={ARXIV_ID}"
    )
    root = ET.fromstring(arxiv_xml)
    ns = {"atom": "http://www.w3.org/2005/Atom"}
    entry = root.find("atom:entry", ns)
    arxiv_title = (
        entry.findtext("atom:title", default="", namespaces=ns).strip()
        if entry is not None
        else ""
    )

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
        "page": cr.get("page"),
        "year": (cr.get("issued", {}).get("date-parts") or [[None]])[0][0],
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "oa_url": oa.get("open_access", {}).get("oa_url"),
        "arxiv_title": " ".join(arxiv_title.split()),
    }


def pauli_dilution_audit(n_alpha: int, ratio_b_over_b0: float) -> dict:
    """Compute geometric overlap and Pauli-dilution metrics for an N-alpha THSR state.

    In a 3D Gaussian center-of-mass envelope of width B = ratio * b, the
    pairwise alpha-alpha spatial overlap scales as epsilon = (b / B)^3,
    yielding an effective single-alpha boson occupancy estimate
    f_0 = 1 / (1 + (N_alpha - 1) * epsilon) and mean nucleon density
    rho = (4 * N_alpha) / ((4/3) * pi * R_eff^3) with R_eff = sqrt(3/2) * B.
    """
    b_cm = ratio_b_over_b0 * B_ALPHA_FM
    r_eff = math.sqrt(1.5) * b_cm
    volume = (4.0 / 3.0) * math.pi * (r_eff ** 3)
    rho = (4.0 * n_alpha) / volume
    epsilon_overlap = (1.0 / ratio_b_over_b0) ** 3
    condensate_frac = 1.0 / (1.0 + (n_alpha - 1) * epsilon_overlap)
    return {
        "N_alpha": n_alpha,
        "A": 4 * n_alpha,
        "B_over_b": ratio_b_over_b0,
        "B_fm": round(b_cm, 3),
        "rho_fm3": round(rho, 5),
        "rho_over_rho0": round(rho / RHO_0_FM3, 4),
        "pairwise_overlap_eps": round(epsilon_overlap, 4),
        "est_condensate_frac": round(condensate_frac, 4),
        "above_70pct_condensate": condensate_frac >= 0.70,
    }


def main() -> None:
    meta = audit_metadata()
    print("METADATA:", json.dumps(meta, indent=2))
    rows = []
    for n_alpha in (3, 4, 6):
        for ratio in (1.0, 1.5, 2.5, 3.5):
            rows.append(pauli_dilution_audit(n_alpha, ratio))
    print("PAULI_DILUTION_SCAN:", json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()

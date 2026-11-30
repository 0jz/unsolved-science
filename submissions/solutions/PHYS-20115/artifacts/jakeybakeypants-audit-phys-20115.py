#!/usr/bin/env python3
"""Reproducible spec-audit script for PHYS-20115 (zero external dependencies).

1. Queries Crossref and OpenAlex live for DOI 10.1016/s0921-4526(00)00430-0
   to verify the source is a closed-access 8-page 2000 review paper by P. Vajda
   rather than a falsifiable theorem or benchmark specification.
2. Evaluates a deterministic fcc RKKY lattice sum Theta_RKKY(x) across hydrogen
   excess x in RH_{2+x} (where n_e = (3 - x) conduction electrons per R site,
   k_F * a = (12 * pi^2 * (3 - x))^(1/3)) over shells within |R|/a <= 3.0,
   showing that magnetic exchange sign/magnitude flips with unstated x, k_F,
   and cutoff radius.
"""
from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request

DOI = "10.1016/s0921-4526(00)00430-0"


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
        "pages": cr.get("page"),
        "published_date_parts": (
            (cr.get("published-print") or cr.get("issued") or {}).get("date-parts") or [[]]
        )[0],
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "oa_url": oa.get("open_access", {}).get("oa_url"),
    }


def fcc_sites_within(r_max_over_a: float = 3.0) -> list[tuple[float, int]]:
    """Return distinct (r/a, multiplicity) shells for fcc lattice (units of a/2)."""
    lim = int(math.ceil(2.0 * r_max_over_a))
    shells: dict[int, int] = {}
    for ix in range(-lim, lim + 1):
        for iy in range(-lim, lim + 1):
            for iz in range(-lim, lim + 1):
                if ix == 0 and iy == 0 and iz == 0:
                    continue
                # fcc condition: ix, iy, iz have the same parity in (a/2) units?
                # Wait: fcc lattice points in (a/2) integer coordinates have (ix+iy), (iy+iz), (ix+iz) all even
                # iff ix, iy, iz are either all-even or two-odd-one-even -> actually standard fcc has
                # ix + iy + iz even in (a/2) coordinates!
                if (ix + iy + iz) % 2 != 0:
                    continue
                r2_quarter = ix * ix + iy * iy + iz * iz
                r_over_a = 0.5 * math.sqrt(r2_quarter)
                if r_over_a <= r_max_over_a + 1e-12:
                    shells[r2_quarter] = shells.get(r2_quarter, 0) + 1
    return [(0.5 * math.sqrt(k), v) for k, v in sorted(shells.items())]


def rkky_kernel(u: float) -> float:
    return (u * math.cos(u) - math.sin(u)) / (u ** 4)


def rkky_scan() -> list[dict]:
    shells = fcc_sites_within(3.0)
    rows = []
    for z_eff in (3.0, 2.0, 1.0, 0.4, 0.1):
        # Free-electron spherical Fermi wavevector with z_eff conduction e- per R atom
        # and 4 R atoms per fcc conventional cell of side a: n_e * a^3 = 4 * z_eff.
        kf_a = (3.0 * (math.pi ** 2) * 4.0 * z_eff) ** (1.0 / 3.0)
        theta_nn = 0.0
        theta_full = 0.0
        for idx, (r_over_a, mult) in enumerate(shells):
            u = 2.0 * kf_a * r_over_a
            contrib = mult * rkky_kernel(u)
            if idx == 0:
                theta_nn = contrib
            theta_full += contrib
        rows.append({
            "z_eff_per_R": z_eff,
            "kF_a": round(kf_a, 4),
            "theta_RKKY_NN": round(theta_nn, 6),
            "theta_RKKY_3a": round(theta_full, 6),
            "preferred_sign": "FM (>0)" if theta_full > 0 else "AFM (<0)",
        })
    return rows


def main() -> None:
    meta = audit_metadata()
    print("METADATA:", json.dumps(meta, indent=2))
    print("FCC_RKKY_SCAN:", json.dumps(rkky_scan(), indent=2))


if __name__ == "__main__":
    main()

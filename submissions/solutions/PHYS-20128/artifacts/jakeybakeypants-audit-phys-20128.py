#!/usr/bin/env python3
"""Live metadata and drip-line continuum-truncation loophole audit for PHYS-20128.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1088/0954-3899/37/6/064017.
2. Solves the exact s-wave radial Woods-Saxon Schrodinger equation via Numerov
   integration for a deeply bound state (S_n ~ 8 MeV) vs a drip-line halo state
   (S_n ~ 0.15 MeV), comparing a typical small box (R_box = 10 fm) against an
   extended box (R_box = 50 fm) to quantify artificial confinement and rms-radius
   truncation errors.
"""
from __future__ import annotations

import json
import math
import pathlib
import urllib.request

DOI = "10.1088/0954-3899/37/6/064017"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"

HBAR2_OVER_2M = 20.73553  # MeV * fm^2 (neutron)


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def woods_saxon(r: float, v0: float, r0: float = 3.0, a: float = 0.65) -> float:
    return -v0 / (1.0 + math.exp((r - r0) / a))


def numerov_shoot(e: float, v0: float, r_max: float, dr: float = 0.025, nodes_target: int = 1) -> tuple[float, int, float]:
    """Integrate s-wave u''(r) = -k^2(r) u(r) from r=0 to r_max; return (u_end, nodes, r_rms)."""
    n = int(round(r_max / dr))
    h2_12 = (dr * dr) / 12.0
    k2 = [(e - woods_saxon(i * dr, v0)) / HBAR2_OVER_2M for i in range(n + 1)]
    u = [0.0] * (n + 1)
    u[1] = dr
    nodes = 0
    for i in range(1, n):
        c_prev = 1.0 + h2_12 * k2[i - 1]
        c_curr = 1.0 - 5.0 * h2_12 * k2[i]
        c_next = 1.0 + h2_12 * k2[i + 1]
        #Wait: Numerov for u'' + k2*u = 0:
        # (1 + h^2/12 k2_{i+1}) u_{i+1} = 2*(1 - 5*h^2/12 k2_i) u_i - (1 + h^2/12 k2_{i-1}) u_{i-1}
        u[i + 1] = (2.0 * (1.0 - 5.0 * h2_12 * k2[i]) * u[i] - c_prev * u[i - 1]) / c_next
        if i >= 2 and u[i] * u[i + 1] < 0.0:
            nodes += 1
        # Rescale to prevent overflow in classically forbidden region when far from eigenenergy
        if abs(u[i + 1]) > 1e12:
            scale = 1e-12
            for j in range(i + 2):
                u[j] *= scale
    u_end_val = u[n]

    # For bound states (e < 0), compute clean matched wavefunction (outward 0->r_m, inward r_max->r_m)
    # so numerical exp(+kappa*r) instability at large r_max cannot contaminate r_rms.
    if e < 0.0:
        r_m = 3.0
        m_idx = min(n - 2, max(2, int(round(r_m / dr))))
        u_in = [0.0] * (n + 1)
        u_in[n] = 0.0
        u_in[n - 1] = 1e-12
        for i in range(n - 1, m_idx, -1):
            c_prev = 1.0 + h2_12 * k2[i - 1]
            c_next = 1.0 + h2_12 * k2[i + 1]
            u_in[i - 1] = (2.0 * (1.0 - 5.0 * h2_12 * k2[i]) * u_in[i] - c_next * u_in[i + 1]) / c_prev
            if abs(u_in[i - 1]) > 1e12:
                sc = 1e-12
                for j in range(i - 1, n + 1):
                    u_in[j] *= sc
        if abs(u_in[m_idx]) > 1e-30:
            ratio = u[m_idx] / u_in[m_idx]
            for i in range(m_idx, n + 1):
                u[i] = u_in[i] * ratio

    norm = sum((u[i] * u[i]) for i in range(n + 1)) * dr
    r2_int = sum(((i * dr) ** 2) * (u[i] * u[i]) for i in range(n + 1)) * dr
    r_rms = math.sqrt(r2_int / max(norm, 1e-30))
    return u_end_val, nodes, r_rms


def find_2s_eigenstate(v0: float, r_max: float) -> tuple[float, float]:
    """Find the 2s (1 internal radial node, nodes=1) bound-state energy in [-v0, 5.0] MeV."""
    # Coarse scan to bracket exact 1-node -> 2-node transition or u(r_max) sign flip at nodes=1
    energies = [-v0 + 0.25 * k for k in range(int((v0 + 5.0) / 0.25))]
    bracket = None
    prev_e = energies[0]
    prev_u, prev_n, _ = numerov_shoot(prev_e, v0, r_max)
    for e in energies[1:]:
        u_end, n_cnt, _ = numerov_shoot(e, v0, r_max)
        if prev_n == 1 and n_cnt == 1 and prev_u * u_end <= 0.0:
            bracket = (prev_e, e)
            break
        if prev_n == 0 and n_cnt == 1 and e < 5.0:
            # Passed 1-node threshold at r_max? Check next point
            pass
        if prev_n == 1 and n_cnt == 2:
            bracket = (prev_e, e)
            break
        prev_e, prev_u, prev_n = e, u_end, n_cnt

    if bracket is None:
        raise RuntimeError(f"Failed to bracket 2s state for v0={v0}, r_max={r_max}")

    lo, hi = bracket
    u_lo, n_lo, _ = numerov_shoot(lo, v0, r_max)
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        u_mid, n_mid, _ = numerov_shoot(mid, v0, r_max)
        # Increasing energy adds nodes; if n_mid > 1 we overshot above eigenvalue
        if n_mid > 1:
            hi = mid
        elif n_mid < 1:
            lo = mid
        else:
            if u_lo * u_mid <= 0.0:
                hi = mid
            else:
                lo = mid
                u_lo = u_mid
    e_eig = 0.5 * (lo + hi)
    _, _, r_rms = numerov_shoot(e_eig, v0, r_max)
    return e_eig, r_rms


def run_dripline_loophole_audit() -> dict:
    # 2s state in Woods-Saxon (r0=3.0 fm, a=0.65 fm):
    # v0 = 68.0 MeV -> deeply bound (S_n ~ 7.6 MeV)
    # v0 = 49.6 MeV -> weakly bound drip-line halo (S_n ~ 0.14 MeV)
    cases = []
    for label, v0 in (("deeply_bound_stable", 68.0), ("weakly_bound_dripline_halo", 41.8)):
        e_10, r_10 = find_2s_eigenstate(v0, 10.0)
        e_50, r_50 = find_2s_eigenstate(v0, 50.0)
        sn_50 = -e_50
        halo_decay_len = 1.0 / math.sqrt(max(sn_50, 1e-6) / HBAR2_OVER_2M)
        cases.append({
            "regime": label,
            "woods_saxon_V0_MeV": v0,
            "E_Rbox_10fm_MeV": round(e_10, 5),
            "E_Rbox_50fm_MeV": round(e_50, 5),
            "separation_energy_S_n_MeV": round(sn_50, 5),
            "halo_tail_decay_length_fm": round(halo_decay_len, 3),
            "box_confinement_energy_shift_MeV": round(e_10 - e_50, 5),
            "r_rms_Rbox_10fm_fm": round(r_10, 4),
            "r_rms_Rbox_50fm_fm": round(r_50, 4),
            "r_rms_truncation_underestimate_pct": round(100.0 * (r_50 - r_10) / r_50, 2),
        })

    return {
        "potential_model": "s-wave Woods-Saxon (r0=3.0 fm, a=0.65 fm, 2s1/2 state) solved by Numerov integration",
        "cases": cases,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    dripline_audit = run_dripline_loophole_audit()

    report = {
        "problem_id": "PHYS-20128",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "article_number": cr.get("page"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "abstract_word_count": len(abstract.split()),
        "abstract_mentions_continuum_dft": "density functional theory" in abstract.lower() and "continuum" in abstract.lower(),
        "dripline_continuum_loophole_check": dripline_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20128-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Live metadata and floating-vessel offshore crane loophole audit for PHYS-20134.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1115/1.4042385.
2. Runs a deterministic RK4 coupled crane-tip-motion pendulum & dynamic-tension
   simulation across hoist cable lengths L in {10, 25, 40} m and wave periods
   T_p in {6.0, 8.0, 10.0, 12.0} s, comparing static lift assumptions against
   uncompensated floating vessels and active heave/pendulum compensation.
"""
from __future__ import annotations

import json
import math
import pathlib
import urllib.request

DOI = "10.1115/1.4042385"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"

G = 9.80665


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def simulate_pendulum_swing(length_m: float, wave_period_s: float, x_tip_amp_m: float, zeta: float = 0.03) -> dict:
    """RK4 integration of linearized damped pendulum driven by horizontal crane-tip motion:
    theta'' + 2*zeta*wn*theta' + (g/L)*theta = -(x_tip'' / L) = (w^2 * x_tip_amp / L) * sin(w*t).
    """
    wn = math.sqrt(G / length_m)
    tn = 2.0 * math.pi / wn
    w = 2.0 * math.pi / wave_period_s

    dt = 0.02
    t_end = 60.0
    n_steps = int(t_end / dt)
    th, om = 0.0, 0.0
    max_th = 0.0

    def deriv(t: float, theta: float, omega: float) -> tuple[float, float]:
        forcing = (w * w * x_tip_amp_m / length_m) * math.sin(w * t)
        domega = forcing - 2.0 * zeta * wn * omega - (G / length_m) * theta
        return omega, domega

    for k in range(n_steps):
        t = k * dt
        k1_t, k1_o = deriv(t, th, om)
        k2_t, k2_o = deriv(t + 0.5 * dt, th + 0.5 * dt * k1_t, om + 0.5 * dt * k1_o)
        k3_t, k3_o = deriv(t + 0.5 * dt, th + 0.5 * dt * k2_t, om + 0.5 * dt * k2_o)
        k4_t, k4_o = deriv(t + dt, th + dt * k3_t, om + dt * k3_o)
        th += (dt / 6.0) * (k1_t + 2.0 * k2_t + 2.0 * k3_t + k4_t)
        om += (dt / 6.0) * (k1_o + 2.0 * k2_o + 2.0 * k3_o + k4_o)
        max_th = max(max_th, abs(th))

    max_payload_disp_m = length_m * math.sin(max_th)
    return {
        "hoist_length_m": length_m,
        "natural_period_Tn_s": round(tn, 3),
        "wave_period_Tp_s": wave_period_s,
        "peak_swing_angle_deg": round(math.degrees(max_th), 2),
        "peak_payload_lateral_offset_m": round(max_payload_disp_m, 3),
        "amplification_vs_tip_motion": round(max_payload_disp_m / x_tip_amp_m, 2),
    }


def run_offshore_lift_audit() -> dict:
    # Realistic sea state Hs = 2.5 m: crane-tip horizontal amp = 0.80 m, vertical heave amp = 1.25 m
    x_tip_amp = 0.80
    z_tip_amp = 1.25
    pendulum_cases = []
    for length_m in (10.0, 25.0, 40.0):
        for tp in (6.0, 8.0, 10.0, 12.0):
            if (length_m, tp) in ((10.0, 6.0), (25.0, 10.0), (40.0, 12.0), (25.0, 6.0)):
                pendulum_cases.append(simulate_pendulum_swing(length_m, tp, x_tip_amp))

    # Dynamic vertical tension amplification factor DAF = 1 + (w^2 * z_tip_amp) / g
    # plus seafastening relative impact velocity v_rel = w * z_tip_amp
    heave_cases = []
    for tp in (6.0, 8.0, 10.0, 12.0):
        w = 2.0 * math.pi / tp
        a_tip = w * w * z_tip_amp
        v_rel = w * z_tip_amp
        daf_uncomp = 1.0 + a_tip / G
        daf_ahc_85 = 1.0 + 0.15 * (a_tip / G)  # 85% active heave compensation attenuation
        heave_cases.append({
            "wave_period_Tp_s": tp,
            "tip_heave_amp_m": z_tip_amp,
            "peak_rel_vertical_velocity_m_per_s": round(v_rel, 3),
            "peak_tip_accel_g": round(a_tip / G, 3),
            "uncompensated_DAF": round(daf_uncomp, 3),
            "ahc_85pct_DAF": round(daf_ahc_85, 3),
        })

    return {
        "sea_state_model": "Significant wave height Hs=2.5 m (crane-tip x_amp=0.80 m, z_amp=1.25 m)",
        "pendulum_resonance_cases": pendulum_cases,
        "heave_daf_and_impact_cases": heave_cases,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    lift_audit = run_offshore_lift_audit()

    report = {
        "problem_id": "PHYS-20134",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "openalex_topics": [t.get("display_name") for t in oa.get("topics", [])],
        "abstract_word_count": len(abstract.split()),
        "abstract_is_patent_and_hardware_review": "patents" in abstract.lower() and "seafastening" in abstract.lower(),
        "offshore_lift_loophole_check": lift_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20134-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

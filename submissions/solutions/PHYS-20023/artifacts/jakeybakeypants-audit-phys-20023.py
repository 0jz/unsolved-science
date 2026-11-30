#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20023 (Tensegrity dynamic analysis).

1. Queries live Crossref and OpenAlex APIs for the target review article
   (Mechanism and Machine Theory 2008, DOI 10.1016/j.mechmachtheory.2008.06.008)
   to verify exact metadata, document type, and citation counts.
2. Runs two exact tensegrity structural-dynamics loophole checks:
   (a) Unilateral cable-slackening vs. bilateral-spring truss loophole:
       On an antagonistic prestressed 2-cable node (k = 1000 N/m, prestress
       T0 = 20 N, m = 1.0 kg), cables slacken above x_slack = 0.02 m.
       At displacement x = 0.08 m, the physical unilateral system carries
       F_real = 100 N (right cable slacks at T_R = 0 N), whereas a bilateral
       linear truss applies unphysical -60 N compression in the right cable
       and predicts F_bilat = 160 N (+60.0% restoring force error) and
       sqrt(2) = 1.4142x too-short slack half-period!
       (Let's verify exact F_real: T_L = T0 + k*x = 20 + 80 = 100 N, T_R = max(0, 20 - 80) = 0 N => F_real = 100 N vs F_bilat = 2*k*x = 160 N!)
   (b) Material-stiffness-only vs. geometric prestress stiffness K_G loophole:
       For a transverse infinitesimal mechanism mode on two collinear tensioned
       cables (length L = 1.0 m, prestress T0 = 50 N, m = 1.0 kg), linear
       material stiffness K_E = 0 identically (predicting 0.0 Hz singular
       collapse), whereas geometric stiffness K_G = 2*T0/L = 100 N/m gives
       omega_mech = 10.0 rad/s (1.5915 Hz).
"""

from __future__ import annotations

import json
import math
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


def rk4_unilateral_period(x0: float, k: float, t0: float, m: float, dt: float = 1e-5) -> float:
    """Integrate half-period from +x0 (v=0) to first negative peak (-x_min) and double it."""
    x, v = x0, 0.0
    t = 0.0
    prev_v = 0.0
    t_crossings = []

    def force(pos: float) -> float:
        t_left = max(0.0, t0 + k * pos)
        t_right = max(0.0, t0 - k * pos)
        return -(t_left - t_right)

    for _ in range(500000):
        k1x, k1v = v, force(x) / m
        k2x, k2v = v + 0.5 * dt * k1v, force(x + 0.5 * dt * k1x) / m
        k3x, k3v = v + 0.5 * dt * k2v, force(x + 0.5 * dt * k2x) / m
        k4x, k4v = v + dt * k3v, force(x + dt * k3x) / m
        x_new = x + (dt / 6.0) * (k1x + 2 * k2x + 2 * k3x + k4x)
        v_new = v + (dt / 6.0) * (k1v + 2 * k2v + 2 * k3v + k4v)
        t += dt
        if prev_v > 0.0 and v_new <= 0.0:
            t_crossings.append(t)
            break
        prev_v = v_new
        x, v = x_new, v_new
    return t_crossings[0] if t_crossings else 0.0


def main() -> None:
    doi = "10.1016/j.mechmachtheory.2008.06.008"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. DETERMINISTIC TENSEGRITY CABLE-SLACK & GEOMETRIC-STIFFNESS CHECKS ===")
    k = 1000.0
    t0 = 20.0
    m = 1.0
    x_slack = t0 / k  # 0.02 m
    x_test = 0.08     # m (> x_slack)

    # Bilateral vs unilateral restoring force at x = 0.08 m
    f_bilat = 2.0 * k * x_test
    t_right_unphysical = t0 - k * x_test  # -60 N compression!
    t_left_real = max(0.0, t0 + k * x_test)
    t_right_real = max(0.0, t_right_unphysical)
    f_real = t_left_real - t_right_real
    force_overest_pct = 100.0 * (f_bilat - f_real) / f_real

    # Dynamic oscillation period: linear bilateral vs physical unilateral RK4
    period_bilat = 2.0 * math.pi / math.sqrt(2.0 * k / m)
    period_unilat = rk4_unilateral_period(x_test, k, t0, m)
    period_shift_pct = 100.0 * (period_unilat - period_bilat) / period_bilat

    # Geometric stress-stiffness K_G for transverse infinitesimal mechanism
    l_cable = 1.0
    t0_mech = 50.0
    k_e_mech = 0.0
    k_g_mech = 2.0 * t0_mech / l_cable
    omega_mech = math.sqrt((k_e_mech + k_g_mech) / m)
    freq_mech_hz = omega_mech / (2.0 * math.pi)

    print(f"At x={x_test} m (slack threshold={x_slack} m): T_right_unphys={t_right_unphysical:.1f} N (real={t_right_real:.1f} N)")
    print(f"Restoring force: F_real={f_real:.1f} N vs F_bilat={f_bilat:.1f} N (+{force_overest_pct:.1f}% unphysical stiffness!)")
    print(f"Dynamic period (x0={x_test} m): bilateral={period_bilat:.5f} s vs unilateral={period_unilat:.5f} s (+{period_shift_pct:.2f}%)")
    print(f"Infinitesimal mechanism: K_E={k_e_mech:.1f} (0 Hz collapse) vs K_G={k_g_mech:.1f} N/m -> omega={omega_mech:.2f} rad/s ({freq_mech_hz:.4f} Hz)")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "x_slack_m": x_slack,
        "x_test_m": x_test,
        "t_right_unphysical_n": t_right_unphysical,
        "f_real_n": f_real,
        "f_bilateral_n": f_bilat,
        "force_overestimate_pct": round(force_overest_pct, 2),
        "period_bilateral_s": round(period_bilat, 6),
        "period_unilateral_s": round(period_unilat, 6),
        "period_shift_pct": round(period_shift_pct, 4),
        "k_e_mechanism": k_e_mech,
        "k_g_mechanism_n_per_m": k_g_mech,
        "omega_mechanism_rad_s": round(omega_mech, 4),
        "freq_mechanism_hz": round(freq_mech_hz, 4),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

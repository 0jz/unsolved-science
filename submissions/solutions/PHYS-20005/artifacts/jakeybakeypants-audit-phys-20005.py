#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20005 (Metaheuristic PID tuning).

1. Queries live Crossref and OpenAlex APIs for the target paper
   (DOI 10.1016/j.heliyon.2022.e09399, Heliyon 2022) to verify exact metadata
   and citation counts.
2. Runs a deterministic RK4 loophole check on plant G(s) = 1 / (s^2 + 2s + 1)
   with filtered PID C(s) = Kp + Ki/s + Kd * N*s/(s + N) (N = 20):
   - Nominal ITAE hacking loophole: without actuator-effort (u_max), high-frequency
     noise gain, or sensitivity/delay-margin constraints, high-gain "ITAE-hacking"
     gains (Kp=80, Ki=40, Kd=25) crush nominal ITAE compared to well-damped
     gains (Kp=2, Ki=1.5, Kd=1), while exploding peak control effort |u|_max
     and destabilizing immediately under a tiny 0.08 s unmodeled delay.
"""

from __future__ import annotations

import json
import urllib.parse
import urllib.request


def fetch_crossref_doi(doi: str) -> dict:
    encoded = urllib.parse.quote(doi, safe="")
    url = f"https://api.crossref.org/works/{encoded}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        msg = json.loads(resp.read().decode("utf-8"))["message"]
    return {
        "doi": msg.get("DOI"),
        "year": (msg.get("issued", {}).get("date-parts") or [[None]])[0][0],
        "journal": (msg.get("container-title") or [""])[0],
        "cited_by_crossref": msg.get("is-referenced-by-count"),
        "title": (msg.get("title") or [""])[0],
    }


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
        "year": msg.get("publication_year"),
        "journal": src.get("display_name"),
        "cited_by_openalex": msg.get("cited_by_count"),
        "title": msg.get("title"),
    }


def simulate_pid(
    kp: float,
    ki: float,
    kd: float,
    delay_s: float = 0.0,
    n_filt: float = 20.0,
    dt: float = 0.001,
    t_end: float = 10.0,
) -> dict:
    """RK4 simulation of G(s) = 1/(s^2 + 2s + 1) with optional feedback delay."""
    steps = int(round(t_end / dt))
    delay_steps = int(round(delay_s / dt))
    y_hist = [0.0] * (steps + delay_steps + 2)

    x1, x2, xi, xf = 0.0, 0.0, 0.0, 0.0
    itae = 0.0
    u_peak = 0.0
    y_peak = 0.0

    for k in range(steps):
        t = k * dt
        y_meas = y_hist[k] if delay_steps > 0 else x1
        e = 1.0 - y_meas
        u_d = kd * n_filt * (e - xf)
        u = kp * e + xi + u_d
        u_peak = max(u_peak, abs(u))
        y_peak = max(y_peak, abs(x1))
        itae += t * abs(1.0 - x1) * dt
        if abs(x1) > 100.0:
            return {
                "kp": kp,
                "ki": ki,
                "kd": kd,
                "delay_s": delay_s,
                "stable": False,
                "itae": None,
                "u_peak": round(u_peak, 4),
                "y_peak": round(y_peak, 4),
            }

        def deriv(s1: float, s2: float, si: float, sf: float) -> tuple[float, float, float, float]:
            err = 1.0 - (y_hist[k] if delay_steps > 0 else s1)
            ctrl = kp * err + si + kd * n_filt * (err - sf)
            return s2, -2.0 * s2 - s1 + ctrl, ki * err, n_filt * (err - sf)

        k1 = deriv(x1, x2, xi, xf)
        k2 = deriv(x1 + 0.5 * dt * k1[0], x2 + 0.5 * dt * k1[1], xi + 0.5 * dt * k1[2], xf + 0.5 * dt * k1[3])
        k3 = deriv(x1 + 0.5 * dt * k2[0], x2 + 0.5 * dt * k2[1], xi + 0.5 * dt * k2[2], xf + 0.5 * dt * k2[3])
        k4 = deriv(x1 + dt * k3[0], x2 + dt * k3[1], xi + dt * k3[2], xf + dt * k3[3])

        x1 += (dt / 6.0) * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        x2 += (dt / 6.0) * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        xi += (dt / 6.0) * (k1[2] + 2 * k2[2] + 2 * k3[2] + k4[2])
        xf += (dt / 6.0) * (k1[3] + 2 * k2[3] + 2 * k3[3] + k4[3])
        y_hist[k + 1 + delay_steps] = x1

    return {
        "kp": kp,
        "ki": ki,
        "kd": kd,
        "delay_s": delay_s,
        "stable": True,
        "itae": round(itae, 6),
        "u_peak": round(u_peak, 4),
        "y_peak": round(y_peak, 6),
    }


def main() -> None:
    doi = "10.1016/j.heliyon.2022.e09399"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: DOI={cr['doi']} | year={cr['year']} | cited_by={cr['cited_by_crossref']} | journal={cr['journal']}")
    print(f"OpenAlex: id={oa['openalex_id']} | year={oa['year']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. DETERMINISTIC PID ITAE-HACKING LOOPHOLE ===")
    damped_nom = simulate_pid(2.0, 1.5, 1.0, delay_s=0.0)
    damped_del = simulate_pid(2.0, 1.5, 1.0, delay_s=0.08)
    hack_nom = simulate_pid(80.0, 40.0, 25.0, delay_s=0.0)
    hack_del = simulate_pid(80.0, 40.0, 25.0, delay_s=0.08)

    itae_ratio = damped_nom["itae"] / hack_nom["itae"]
    u_ratio = hack_nom["u_peak"] / damped_nom["u_peak"]
    print(f"Well-damped nominal: ITAE={damped_nom['itae']}, u_peak={damped_nom['u_peak']}, delayed(0.08s) stable={damped_del['stable']}")
    print(f"High-gain ITAE-hack nominal: ITAE={hack_nom['itae']} ({itae_ratio:.1f}x smaller), u_peak={hack_nom['u_peak']} ({u_ratio:.1f}x larger!), delayed(0.08s) stable={hack_del['stable']}")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "damped_nominal": damped_nom,
        "damped_delayed_80ms": damped_del,
        "high_gain_nominal": hack_nom,
        "high_gain_delayed_80ms": hack_del,
        "itae_improvement_ratio": round(itae_ratio, 4),
        "u_peak_explosion_ratio": round(u_ratio, 4),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

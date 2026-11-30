#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20004 (Anti-windup design survey).

1. Queries live Crossref and OpenAlex APIs for the target paper
   (Tarbouriech & Turner 2009, IET Control Theory & Applications,
   DOI 10.1049/iet-cta:20070435) to verify exact metadata and citations.
2. Runs deterministic numerical loophole checks demonstrating why PHYS-20004
   cannot be verified without an explicit anti-loophole benchmark:
   (a) Small-signal evasion loophole on plant G(s) = 1 / (s * (s + 1)) with PI
       controller (Kp=2.0, Ki=2.0) and actuator saturation |u| <= 1.0:
       - At reference r = 0.2, peak |u| <= 0.4 < 1.0 (zero saturation), so naive
         PI and back-calculation anti-windup produce IDENTICAL trajectories.
       - At reference r = 2.0 (step saturates actuator at u=1.0), uncompensated
         PI suffers massive integrator windup overshoot vs. back-calculation AW.
   (b) Open-loop unstable plant null-controllable domain bound: for
       x'(t) = a*x(t) + sat(u) with a = 1.0 and |u| <= 1.0, global asymptotic
       stability is impossible for |x(0)| >= u_max / a = 1.0; any specification
       omitting the regional domain of attraction (ROA) or disturbance L2-gain
       threshold is ill-posed.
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


def simulate_pi_sat(
    r: float,
    k_aw: float,
    kp: float = 2.0,
    ki: float = 2.0,
    u_max: float = 1.0,
    dt: float = 0.001,
    t_end: float = 15.0,
) -> dict:
    """RK4 simulation of x1' = x2, x2' = -x2 + sat(u), y = x1 with PI + back-calc AW."""
    x1, x2, xi = 0.0, 0.0, 0.0
    steps = int(round(t_end / dt))
    y_max = 0.0
    u_lin_max = 0.0
    iae = 0.0
    sat_steps = 0

    def sat(val: float) -> float:
        return max(-u_max, min(u_max, val))

    for _ in range(steps):
        e = r - x1
        u_lin = kp * e + ki * xi
        u_act = sat(u_lin)
        u_lin_max = max(u_lin_max, abs(u_lin))
        if abs(u_lin) > u_max:
            sat_steps += 1
        y_max = max(y_max, x1)
        iae += abs(e) * dt

        def deriv(s1: float, s2: float, si: float) -> tuple[float, float, float]:
            err = r - s1
            ul = kp * err + ki * si
            ua = sat(ul)
            return s2, -s2 + ua, err + k_aw * (ua - ul)

        k1 = deriv(x1, x2, xi)
        k2 = deriv(x1 + 0.5 * dt * k1[0], x2 + 0.5 * dt * k1[1], xi + 0.5 * dt * k1[2])
        k3 = deriv(x1 + 0.5 * dt * k2[0], x2 + 0.5 * dt * k2[1], xi + 0.5 * dt * k2[2])
        k4 = deriv(x1 + dt * k3[0], x2 + dt * k3[1], xi + dt * k3[2])

        x1 += (dt / 6.0) * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        x2 += (dt / 6.0) * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        xi += (dt / 6.0) * (k1[2] + 2 * k2[2] + 2 * k3[2] + k4[2])

    overshoot_pct = max(0.0, 100.0 * (y_max - r) / r)
    return {
        "r": r,
        "k_aw": k_aw,
        "peak_u_lin": round(u_lin_max, 6),
        "sat_fraction": round(sat_steps / steps, 6),
        "overshoot_pct": round(overshoot_pct, 4),
        "iae": round(iae, 6),
    }


def main() -> None:
    doi = "10.1049/iet-cta:20070435"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: DOI={cr['doi']} | year={cr['year']} | cited_by={cr['cited_by_crossref']} | journal={cr['journal']}")
    print(f"OpenAlex: id={oa['openalex_id']} | year={oa['year']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. DETERMINISTIC ANTI-WINDUP LOOPHOLE CHECKS ===")
    small_no_aw = simulate_pi_sat(r=0.2, k_aw=0.0)
    small_with_aw = simulate_pi_sat(r=0.2, k_aw=2.0)
    large_no_aw = simulate_pi_sat(r=2.0, k_aw=0.0)
    large_with_aw = simulate_pi_sat(r=2.0, k_aw=2.0)

    # Open-loop unstable scalar plant x' = a*x + sat(u), a=1.0, u_max=1.0
    a_unstable, u_max = 1.0, 1.0
    roa_bound = u_max / a_unstable

    print(f"Small-signal r=0.2 (no AW vs AW=2.0): overshoot={small_no_aw['overshoot_pct']}% vs {small_with_aw['overshoot_pct']}%, sat_fraction={small_no_aw['sat_fraction']}")
    print(f"Large-signal r=2.0 (no AW): overshoot={large_no_aw['overshoot_pct']}%, IAE={large_no_aw['iae']}, sat_fraction={large_no_aw['sat_fraction']}")
    print(f"Large-signal r=2.0 (AW=2.0): overshoot={large_with_aw['overshoot_pct']}%, IAE={large_with_aw['iae']}, sat_fraction={large_with_aw['sat_fraction']}")
    print(f"Unstable plant x'=x+sat(u) null-controllable ROA radius |x(0)| < {roa_bound}")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "small_signal_no_aw": small_no_aw,
        "small_signal_with_aw": small_with_aw,
        "large_signal_no_aw": large_no_aw,
        "large_signal_with_aw": large_with_aw,
        "unstable_roa_bound": roa_bound,
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

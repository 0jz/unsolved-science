#!/usr/bin/env python3
"""Reproducible spec audit script for GEO-10005 (fluvial erosion & transport laws).

1. Queries the live Crossref REST API for seminal papers on the stream-power
   law and the tools-and-cover bedrock incision mechanism (Whipple & Tucker 1999;
   Sklar & Dietrich 2001, 2004; Turowski et al. 2007) to verify exact DOIs,
   publication years, and citation counts.
2. Runs a deterministic numerical demonstration of two core specification loopholes
   in GEO-10005:
   (a) Tools-vs-cover non-monotonicity: Sklar & Dietrich's parabolic incision
       efficiency f(r) = r * (1 - r) for r = q_s / q_t peaks at r = 0.5 (max 0.25)
       and vanishes at r = 0 (no tools) and r = 1 (complete alluvial cover),
       producing a two-branch equifinality where distinct sediment-supply ratios
       r_tool < 0.5 and r_cover = 1 - r_tool > 0.5 yield the EXACT same erosion rate.
   (b) Steady-state slope-area equifinality: at uplift-erosion equilibrium (E = U),
       a pure detachment-limited stream-power model E = K * A^m * S^n and a
       sediment-flux-dependent tools-and-cover model can produce indistinguishable
       steady-state channel concavity theta = m / n = 0.45 across orders of
       magnitude in drainage area A, proving that bulk steady-state topography
       alone cannot separate competing laws without transient / flux constraints.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request

DOIS = [
    "10.1029/1999jb900120",  # Whipple & Tucker 1999 (stream-power incision)
    "10.1130/0091-7613(2001)029<1087:sarsco>2.0.co;2",  # Sklar & Dietrich 2001
    "10.1029/2003wr002496",  # Sklar & Dietrich 2004 (saltation-abrasion model)
    "10.1029/2006jf000697",  # Turowski et al. 2007 (cover effect)
]


def fetch_crossref(doi: str) -> dict:
    encoded = urllib.parse.quote(doi, safe="")
    url = f"https://api.crossref.org/works/{encoded}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        payload = json.loads(resp.read().decode("utf-8"))["message"]
    title = (payload.get("title") or [""])[0]
    issued = (payload.get("issued", {}).get("date-parts") or [[None]])[0][0]
    cited_by = payload.get("is-referenced-by-count")
    journal = (payload.get("container-title") or [""])[0]
    return {
        "doi": payload.get("DOI", doi),
        "year": issued,
        "journal": journal,
        "cited_by_crossref": cited_by,
        "title": title,
    }


def tools_cover_efficiency(r: float) -> float:
    """Linear cover / linear tools incision efficiency f(r) = r * (1 - r)."""
    return max(0.0, r * (1.0 - r))


def exp_cover_efficiency(r: float) -> float:
    """Exponential cover alternative (Turowski et al. 2007) g(r) = r * exp(-r)."""
    return max(0.0, r * math.exp(-r))


def main() -> None:
    print("=== 1. LIVE CROSSREF METADATA ===")
    refs = []
    for doi in DOIS:
        info = fetch_crossref(doi)
        refs.append(info)
        print(
            f"DOI={info['doi']} | year={info['year']} | "
            f"cited_by={info['cited_by_crossref']} | journal={info['journal']}"
        )

    print("\n=== 2. DETERMINISTIC LOOPHOLE CALCULATIONS ===")
    # (a) Parabolic tools-vs-cover equifinality
    r_grid = [i / 10.0 for i in range(11)]
    f_vals = {r: round(tools_cover_efficiency(r), 6) for r in r_grid}
    r_peak = 0.5
    f_peak = tools_cover_efficiency(r_peak)
    # Example matched pair: f(0.2) == f(0.8) == 0.16
    r_low, r_high = 0.2, 0.8
    f_low = tools_cover_efficiency(r_low)
    f_high = tools_cover_efficiency(r_high)
    # Exponential cover peak at r = 1.0 (g = 1/e)
    g_peak = exp_cover_efficiency(1.0)
    print(f"Linear-cover peak: r={r_peak}, f_max={f_peak:.4f}")
    print(f"Equifinal pair (linear cover): f({r_low})={f_low:.4f} vs f({r_high})={f_high:.4f} (diff={abs(f_low-f_high):.2e})")
    print(f"Exponential-cover peak: r=1.0, g_max={g_peak:.6f}")

    # (b) Steady-state slope-area equifinality at uplift U = 1e-3 m/yr
    # Stream power: E = K_sp * A^m * S^n => S(A) = (U / K_sp)^(1/n) * A^(-m/n)
    # Tools-cover steady state with proportional sediment flux q_s = beta * U * A / W,
    # where capacity q_t = k_t * A^m_t * S^n_t and abrasion prefactor = k_a * A^m_a * S^n_a:
    # At constant regime ratio r = q_s / q_t (e.g. r=0.2 vs r=0.8), effective erodibility
    # K_eff = K_0 * f(r) absorbs into (U / K_eff)^(1/n), leaving concavity theta = m/n unchanged!
    U = 1.0e-3  # m/yr
    m, n = 0.45, 1.0
    theta = m / n
    K_sp = 1.0e-6  # m^(1 - 2m) / yr
    # Two distinct tools-cover parameterizations producing identical S(A) at U = 1e-3 m/yr:
    # Case 1 (tools-limited r=0.2): K_0_A = K_sp / f(0.2)
    # Case 2 (cover-limited r=0.8): K_0_B = K_sp / f(0.8)
    # Case 3 (stream-power, no cover): K_sp
    areas_km2 = [1.0, 10.0, 100.0, 1000.0]
    slopes_sp = []
    slopes_tc_low = []
    slopes_tc_high = []
    K_0 = K_sp / f_low
    for a_km2 in areas_km2:
        a_m2 = a_km2 * 1.0e6
        s_sp = (U / K_sp) ** (1.0 / n) * (a_m2 ** (-theta))
        s_low = (U / (K_0 * f_low)) ** (1.0 / n) * (a_m2 ** (-theta))
        s_high = (U / (K_0 * f_high)) ** (1.0 / n) * (a_m2 ** (-theta))
        slopes_sp.append(s_sp)
        slopes_tc_low.append(s_low)
        slopes_tc_high.append(s_high)

    max_rel_diff = max(
        abs(a - b) / a for a, b in zip(slopes_sp, slopes_tc_high)
    )
    print(f"Steady-state concavity theta=m/n={theta:.2f}")
    print(f"S(A=100 km^2): stream-power={slopes_sp[2]:.6e}, tc_low(r=0.2)={slopes_tc_low[2]:.6e}, tc_high(r=0.8)={slopes_tc_high[2]:.6e}")
    print(f"Max relative S(A) difference across A=[1..1000 km^2]: {max_rel_diff:.2e}")

    summary = {
        "crossref_references": refs,
        "tools_cover_grid": f_vals,
        "linear_cover_peak": {"r": r_peak, "f_max": f_peak},
        "exp_cover_peak": {"r": 1.0, "g_max": round(g_peak, 6)},
        "equifinal_pair": {"r_low": r_low, "r_high": r_high, "f_value": f_low},
        "steady_state_concavity": theta,
        "S_at_100km2": round(slopes_sp[2], 8),
        "max_relative_slope_diff": max_rel_diff,
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

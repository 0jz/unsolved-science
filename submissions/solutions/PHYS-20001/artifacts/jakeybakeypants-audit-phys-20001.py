#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20001 (Time-delay systems survey).

1. Queries the live Crossref REST API for:
   - Target DOI 10.1016/s0005-1098(03)00167-5 (Richard 2003, Automatica)
   - Subsequent landmark follow-up on delay-dependent LMI conservatism
     (Seuret & Gouaisbaut 2013, Wirtinger-based integral inequality) via
     Crossref bibliographic query.
2. Demonstrates two specification loopholes in PHYS-20001:
   (a) Survey/boilerplate loophole: the catalog statement contains zero concrete
       mathematical claim, referencing only a 2003 survey paper that poses
       multiple distinct open problems (stability of neutral/time-varying
       delay systems, predictor robustness, delayed control).
   (b) Rational-approximation & conservatism loophole on canonical scalar DDE
       x'(t) = -a*x(t) - b*x(t - tau) with a = 1.0, b = 2.0:
       - Exact analytical delay margin: tau_max = arccos(-a/b)/sqrt(b^2 - a^2)
         = 2*pi/(3*sqrt(3)) ~= 1.20919958 s.
       - Delay-independent criterion (|b| <= a): falsely rejects all tau > 0.
       - First-order Pade[1/1] approximation e^{-tau*s} ~= (1 - tau*s/2)/(1 + tau*s/2):
         yields critical delay tau_pade11 = 2/(b - a) = 2.0 s, overestimating
         the true stability limit by +65.40% (an unsafe false positive).
"""

from __future__ import annotations

import json
import math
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


def search_openalex(query: str) -> dict:
    qs = urllib.parse.urlencode({"search": query, "per-page": 1})
    url = f"https://api.openalex.org/works?{qs}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        items = json.loads(resp.read().decode("utf-8"))["results"]
    msg = items[0]
    src = (msg.get("primary_location") or {}).get("source") or {}
    return {
        "doi": (msg.get("doi") or "").replace("https://doi.org/", ""),
        "openalex_id": msg.get("id"),
        "year": msg.get("publication_year"),
        "journal": src.get("display_name"),
        "cited_by_openalex": msg.get("cited_by_count"),
        "title": msg.get("title"),
    }


def verify_crossing(a: float, b: float, tau: float) -> float:
    """Characteristic equation residual |j*w + a + b*exp(-j*w*tau)| at w = sqrt(b^2 - a^2)."""
    w = math.sqrt(b * b - a * a)
    re = a + b * math.cos(w * tau)
    im = w - b * math.sin(w * tau)
    return math.hypot(re, im)


def main() -> None:
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    richard_2003 = fetch_crossref_doi("10.1016/s0005-1098(03)00167-5")
    seuret_2013 = search_openalex("Wirtinger-based integral inequality Application to time-delay systems")
    print(f"Source (Crossref Richard 2003): DOI={richard_2003['doi']} | year={richard_2003['year']} | cited_by={richard_2003['cited_by_crossref']} | title={richard_2003['title']}")
    print(f"Follow-up (OpenAlex Seuret 2013): DOI={seuret_2013['doi']} | year={seuret_2013['year']} | cited_by={seuret_2013['cited_by_openalex']} | title={seuret_2013['title']}")

    print("\n=== 2. DETERMINISTIC DELAY-MARGIN LOOPHOLE CHECK ===")
    # Canonical scalar DDE: x'(t) = -a*x(t) - b*x(t - tau)
    a, b = 1.0, 2.0
    w_crit = math.sqrt(b * b - a * a)
    tau_exact = math.acos(-a / b) / w_crit
    char_residual = verify_crossing(a, b, tau_exact)

    # Pade[1/1] approximation: (s + a)(1 + tau*s/2) + b(1 - tau*s/2) = 0
    # => (tau/2)*s^2 + (1 + a*tau/2 - b*tau/2)*s + (a + b) = 0
    # Routh-Hurwitz stability requires 1 + (a - b)*tau/2 > 0 => tau < 2/(b - a)
    tau_pade11 = 2.0 / (b - a)
    pade11_overestimate_pct = 100.0 * (tau_pade11 - tau_exact) / tau_exact

    # Pade[2/2] approximation: e^{-tau*s} ~= (1 - tau*s/2 + (tau*s)^2/12) / (1 + tau*s/2 + (tau*s)^2/12)
    # Roots cross imaginary axis at s = j*w where rational phase equals -pi + arccos(-a/b) or magnitude 1:
    # Closed-form crossing for (a + jw) + b*(1 - x^2/12 - j*x/2)/(1 - x^2/12 + j*x/2) = 0 with x = w*tau:
    # Phase of Pade[2/2] at w_crit: 2 * atan2(x/2, 1 - x^2/12) = acos(-a/b)
    theta_target = math.acos(-a / b)
    t_half = math.tan(theta_target / 2.0)  # = (x/2) / (1 - x^2/12) => (t_half/12)*x^2 + 0.5*x - t_half = 0
    disc = 0.25 + 4.0 * (t_half / 12.0) * t_half
    x_pade22 = (-0.5 + math.sqrt(disc)) / (2.0 * (t_half / 12.0))
    tau_pade22 = x_pade22 / w_crit
    pade22_error_pct = 100.0 * (tau_pade22 - tau_exact) / tau_exact

    print(f"Parameters: a={a}, b={b}, w_crit={w_crit:.8f} rad/s")
    print(f"Exact delay margin tau_exact = {tau_exact:.8f} s (characteristic residual = {char_residual:.2e})")
    print(f"Delay-independent bound (|b|<=a): violates condition -> tau_indep = 0.0 s (100% false negative)")
    print(f"Pade[1/1] bound: tau_pade11 = {tau_pade11:.8f} s (overestimates by +{pade11_overestimate_pct:.2f}% -> unsafe)")
    print(f"Pade[2/2] bound: tau_pade22 = {tau_pade22:.8f} s (error = {pade22_error_pct:+.4f}%)")

    summary = {
        "crossref_references": [richard_2003, seuret_2013],
        "dde_params": {"a": a, "b": b, "w_crit": round(w_crit, 8)},
        "tau_exact_s": round(tau_exact, 8),
        "char_residual": char_residual,
        "tau_delay_indep_s": 0.0,
        "tau_pade11_s": round(tau_pade11, 8),
        "pade11_overestimate_pct": round(pade11_overestimate_pct, 4),
        "tau_pade22_s": round(tau_pade22, 8),
        "pade22_error_pct": round(pade22_error_pct, 4),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Live metadata and MEMS electrostatic pull-in truncation loophole audit for PHYS-20154.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.3390/sym16020253, recording
   its explicit CAS-module upgrade purpose and Statistical Mechanics misfiling.
2. Quantifies electrostatic MEMS force (1 - x)^(-2) Taylor-truncation errors
   for N in {3, 5, 9, 15} and integrates the exact rational vs Taylor-truncated
   MEMS oscillator x'' + delta*x' + x = beta*(1 + A*cos(w*t))^2 / (1 - x)^2
   near static pull-in (beta_c = 4/27 = 0.14815).
"""
from __future__ import annotations

import json
import math
import pathlib
import time
import urllib.error
import urllib.request

DOI = "10.3390/sym16020253"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json(url: str) -> dict:
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=20) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt < 3:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Failed to fetch {url}")


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def taylor_inv_1_minus_x_sq(x: float, degree: int) -> float:
    """Truncated series sum_{k=0..degree} (k+1) * x^k for 1 / (1 - x)^2."""
    total = 0.0
    xk = 1.0
    for k in range(degree + 1):
        total += (k + 1) * xk
        xk *= x
    return total


def simulate_mems(beta: float, ac_amp: float, degree: int | None, t_end: float = 40.0, dt: float = 0.005) -> dict:
    """RK4 integration of x'' + 0.05*x' + x = beta*(1 + A*cos(0.95*t))^2 * F(x)."""
    delta = 0.05
    omega = 0.95
    x, v = 0.0, 0.0
    max_x = 0.0
    n_steps = int(round(t_end / dt))

    def force(xx: float) -> float:
        if degree is None:
            if xx >= 0.999:
                return 1e6
            return 1.0 / ((1.0 - xx) ** 2)
        return taylor_inv_1_minus_x_sq(xx, degree)

    for step in range(n_steps):
        t = step * dt

        def deriv(tt: float, xx: float, vv: float) -> tuple[float, float]:
            drive = beta * ((1.0 + ac_amp * math.cos(omega * tt)) ** 2) * force(xx)
            return vv, drive - delta * vv - xx

        k1_x, k1_v = deriv(t, x, v)
        k2_x, k2_v = deriv(t + 0.5 * dt, x + 0.5 * dt * k1_x, v + 0.5 * dt * k1_v)
        k3_x, k3_v = deriv(t + 0.5 * dt, x + 0.5 * dt * k2_x, v + 0.5 * dt * k2_v)
        k4_x, k4_v = deriv(t + dt, x + dt * k3_x, v + dt * k3_v)
        x += (dt / 6.0) * (k1_x + 2.0 * k2_x + 2.0 * k3_x + k4_x)
        v += (dt / 6.0) * (k1_v + 2.0 * k2_v + 2.0 * k3_v + k4_v)
        if not math.isfinite(x) or x >= 0.995:
            return {"pull_in_collapse": True, "collapse_time": round(t + dt, 3), "max_x": 1.0}
        max_x = max(max_x, x)

    return {"pull_in_collapse": False, "collapse_time": None, "max_x": round(max_x, 5)}


def run_mems_loophole_audit() -> dict:
    # 1. Pointwise electrostatic force truncation error at x = 0.333 (static pull-in), 0.60, 0.85
    force_errors = []
    for x in (0.333333, 0.60, 0.85):
        exact = 1.0 / ((1.0 - x) ** 2)
        row: dict[str, object] = {"x": round(x, 4), "exact_force": round(exact, 4), "truncations": {}}
        for deg in (3, 5, 9, 15):
            approx = taylor_inv_1_minus_x_sq(x, deg)
            rel_err_pct = 100.0 * abs(exact - approx) / exact
            row["truncations"][f"N={deg}"] = {  # type: ignore[index]
                "approx_force": round(approx, 4),
                "rel_underestimate_pct": round(rel_err_pct, 2),
            }
        force_errors.append(row)

    # 2. Dynamic pull-in test at beta = 0.11 (< static 4/27=0.14815), AC amplitude A = 0.45
    # Exact rational MEMS collapses via dynamic pull-in, while low-N polynomial CAS models stay bounded!
    dyn_cases = {
        "exact_rational": simulate_mems(beta=0.11, ac_amp=0.45, degree=None),
        "taylor_N=3": simulate_mems(beta=0.11, ac_amp=0.45, degree=3),
        "taylor_N=5": simulate_mems(beta=0.11, ac_amp=0.45, degree=5),
        "taylor_N=9": simulate_mems(beta=0.11, ac_amp=0.45, degree=9),
    }

    return {
        "static_pull_in_critical_beta": round(4.0 / 27.0, 6),
        "electrostatic_force_truncation_errors": force_errors,
        "dynamic_pull_in_beta_0.11_A_0.45": dyn_cases,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    mems_audit = run_mems_loophole_audit()

    report = {
        "problem_id": "PHYS-20154",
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
        "openalex_topics": [t.get("display_name") for t in oa.get("topics", [])],
        "abstract_mentions_cas_module_upgrades_sole_purpose": (
            "subsequent licensed versions of cas" in abstract.lower()
        ),
        "mems_loophole_check": mems_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20154-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

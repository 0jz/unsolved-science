#!/usr/bin/env python3
"""Live metadata and Painleve-I movable-pole / separatrix loophole audit for PHYS-20150.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1007/s10255-005-5153-4,
   exposing zero abstract in both APIs, closed OA, and Fluid Dynamics misfiling.
2. Integrates the first Painleve equation y'' = 6*y^2 + x via fine RK4 (dx=5e-4)
   to quantify finite movable double-pole blow-up x_p, exact Laurent residue
   (x - x_p)^2 * y(x) -> 1, and negative-axis separatrix sensitivity.
"""
from __future__ import annotations

import json
import math
import pathlib
import time
import urllib.error
import urllib.request

DOI = "10.1007/s10255-005-5153-4"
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


def rk4_painleve_i(x0: float, y0: float, yp0: float, h: float, max_steps: int, stop_y: float = 1e4) -> dict:
    """Integrate y'' = 6*y^2 + x with step h (can be positive or negative)."""
    x, y, yp = x0, y0, yp0
    prev_inv_sqrt_y = None
    prev_x = x
    laurent_pole_est = None
    laurent_coeff_est = None
    last_y = y

    for step in range(1, max_steps + 1):
        def f(xx: float, yy: float, yyp: float) -> tuple[float, float]:
            return yyp, 6.0 * yy * yy + xx

        k1_y, k1_p = f(x, y, yp)
        k2_y, k2_p = f(x + 0.5 * h, y + 0.5 * h * k1_y, yp + 0.5 * h * k1_p)
        k3_y, k3_p = f(x + 0.5 * h, y + 0.5 * h * k2_y, yp + 0.5 * h * k2_p)
        k4_y, k4_p = f(x + h, y + h * k3_y, yp + h * k3_p)
        y_new = y + (h / 6.0) * (k1_y + 2.0 * k2_y + 2.0 * k3_y + k4_y)
        yp_new = yp + (h / 6.0) * (k1_p + 2.0 * k2_p + 2.0 * k3_p + k4_p)
        x_new = x + h

        if not (math.isfinite(y_new) and math.isfinite(yp_new)):
            break
        if y_new > 100.0:
            inv_sqrt = 1.0 / math.sqrt(y_new)
            if prev_inv_sqrt_y is not None:
                # Linear extrapolation of 1/sqrt(y) -> 0 gives movable double pole x_p
                slope = (inv_sqrt - prev_inv_sqrt_y) / h
                if abs(slope) > 1e-12:
                    laurent_pole_est = x_new - inv_sqrt / slope
                    # Check (x - x_p)^2 * y at previous point
                    laurent_coeff_est = ((prev_x - laurent_pole_est) ** 2) * y
            prev_inv_sqrt_y = inv_sqrt
            prev_x = x_new

        x, y, yp = x_new, y_new, yp_new
        last_y = y
        if abs(y) >= stop_y:
            return {
                "blew_up": True,
                "stop_x": round(x, 6),
                "estimated_double_pole_xp": round(laurent_pole_est, 6) if laurent_pole_est is not None else None,
                "laurent_leading_coeff_check": round(laurent_coeff_est, 4) if laurent_coeff_est is not None else None,
            }

    return {
        "blew_up": False,
        "end_x": round(x, 6),
        "end_y": round(last_y, 6),
        "end_yp": round(yp, 6),
    }


def run_painleve_loophole_audit() -> dict:
    # Check A: Movable double-pole blow-up on forward axis x > 0 for various (y0, yp0)
    forward_poles = []
    for y0, yp0 in ((0.0, 0.0), (0.0, 1.0), (0.0, -1.0), (1.0, 0.0)):
        res = rk4_painleve_i(0.0, y0, yp0, h=5e-4, max_steps=20000)
        forward_poles.append({"y0": y0, "yp0": yp0, **res})

    # Check B: Negative-axis separatrix / oscillatory-vs-pole sensitivity near x = -4.0
    # At x = -4.0, real asymptotic branch is y_minus = -sqrt(4/6) = -0.81649658
    # Small perturbations delta_y around y_minus split into oscillatory vs finite-pole blow-up!
    x_start = -4.0
    y_asym = -math.sqrt(4.0 / 6.0)
    yp_asym = 1.0 / (12.0 * abs(y_asym))
    neg_axis_cases = []
    for delta in (-0.25, -0.05, 0.0, 0.05, 0.25):
        res = rk4_painleve_i(x_start, y_asym + delta, yp_asym, h=-5e-4, max_steps=16000)
        neg_axis_cases.append({"delta_y0": delta, **res})

    return {
        "ode": "Painleve I: y'' = 6*y^2 + x (RK4 step |h|=5e-4)",
        "forward_movable_double_poles": forward_poles,
        "negative_axis_separatrix_from_x_-4": neg_axis_cases,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    p1_audit = run_painleve_loophole_audit()

    report = {
        "problem_id": "PHYS-20150",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "pages": cr.get("page"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "openalex_topics": [t.get("display_name") for t in oa.get("topics", [])],
        "has_openalex_abstract": bool(oa.get("abstract_inverted_index")),
        "has_crossref_abstract": bool(cr.get("abstract")),
        "painleve_i_loophole_check": p1_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20150-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

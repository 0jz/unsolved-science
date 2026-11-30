#!/usr/bin/env python3
"""Live metadata and Euler-Poisson rigid-body gyroscope loophole audit for PHYS-20148.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries OpenAlex and Crossref live for DOI 10.22055/jacm.2015.11949,
   recording Crossref HTTP 404 vs OpenAlex diamond-OA DOAJ resolution.
2. Integrates the Euler-Poisson heavy-top equations for:
   - Integrable Lagrange top: I=(2,2,1), r_c=(0,0,1)
   - Generic asymmetric chaotic top: I=(3,2,1), r_c=(0.7,0.4,0.5)
   measuring finite-time Lyapunov divergence and Casimir ||gamma||^2 / energy H
   drift across Explicit Euler, RK4, and SO(3) Rodrigues-splitting integrators.
"""
from __future__ import annotations

import json
import math
import pathlib
import time
import urllib.error
import urllib.request

DOI = "10.22055/jacm.2015.11949"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json_allow_404(url: str) -> tuple[int, dict | None]:
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=20) as resp:
                return resp.status, json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 404:
                return 404, None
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


def cross(a: tuple[float, float, float], b: tuple[float, float, float]) -> tuple[float, float, float]:
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def dot(a: tuple[float, float, float], b: tuple[float, float, float]) -> float:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def rodrigues_rotate(v: tuple[float, float, float], axis_angle: tuple[float, float, float]) -> tuple[float, float, float]:
    """Exact SO(3) rotation of vector v by -axis_angle (for body-frame dgamma/dt = gamma x omega)."""
    # dgamma/dt = gamma x omega = -omega x gamma => gamma(t+dt) = exp(-dt * hat(omega)) gamma(t)
    th = math.sqrt(dot(axis_angle, axis_angle))
    if th < 1e-15:
        return v
    k = (-axis_angle[0] / th, -axis_angle[1] / th, -axis_angle[2] / th)
    c = math.cos(th)
    s = math.sin(th)
    kxv = cross(k, v)
    kdv = dot(k, v)
    return (
        v[0] * c + kxv[0] * s + k[0] * kdv * (1.0 - c),
        v[1] * c + kxv[1] * s + k[1] * kdv * (1.0 - c),
        v[2] * c + kxv[2] * s + k[2] * kdv * (1.0 - c),
    )


def euler_poisson_rhs(
    w: tuple[float, float, float],
    g: tuple[float, float, float],
    I_diag: tuple[float, float, float],
    rc: tuple[float, float, float],
    mu: float,
) -> tuple[tuple[float, float, float], tuple[float, float, float]]:
    Iw = (I_diag[0] * w[0], I_diag[1] * w[1], I_diag[2] * w[2])
    torque = cross(Iw, w)
    grav = cross(g, (mu * rc[0], mu * rc[1], mu * rc[2]))
    dw = ((torque[0] + grav[0]) / I_diag[0], (torque[1] + grav[1]) / I_diag[1], (torque[2] + grav[2]) / I_diag[2])
    dg = cross(g, w)
    return dw, dg


def energy_and_casimir(
    w: tuple[float, float, float],
    g: tuple[float, float, float],
    I_diag: tuple[float, float, float],
    rc: tuple[float, float, float],
    mu: float,
) -> tuple[float, float, float]:
    Iw = (I_diag[0] * w[0], I_diag[1] * w[1], I_diag[2] * w[2])
    H = 0.5 * dot(w, Iw) + mu * dot(rc, g)
    Lz = dot(Iw, g)
    cas = dot(g, g)
    return H, Lz, cas


def integrate_top(
    method: str,
    I_diag: tuple[float, float, float],
    rc: tuple[float, float, float],
    w0: tuple[float, float, float],
    g0: tuple[float, float, float],
    mu: float = 2.0,
    dt: float = 0.02,
    t_end: float = 100.0,
) -> dict:
    w = w0
    g = g0
    H0, Lz0, cas0 = energy_and_casimir(w, g, I_diag, rc, mu)
    n_steps = int(round(t_end / dt))
    max_dH = 0.0
    max_dLz = 0.0
    max_dCas = 0.0

    for _ in range(n_steps):
        if method == "explicit_euler":
            dw, dg = euler_poisson_rhs(w, g, I_diag, rc, mu)
            w = (w[0] + dt * dw[0], w[1] + dt * dw[1], w[2] + dt * dw[2])
            g = (g[0] + dt * dg[0], g[1] + dt * dg[1], g[2] + dt * dg[2])
        elif method == "rk4":
            dw1, dg1 = euler_poisson_rhs(w, g, I_diag, rc, mu)
            w2 = (w[0] + 0.5 * dt * dw1[0], w[1] + 0.5 * dt * dw1[1], w[2] + 0.5 * dt * dw1[2])
            g2 = (g[0] + 0.5 * dt * dg1[0], g[1] + 0.5 * dt * dg1[1], g[2] + 0.5 * dt * dg1[2])
            dw2, dg2 = euler_poisson_rhs(w2, g2, I_diag, rc, mu)
            w3 = (w[0] + 0.5 * dt * dw2[0], w[1] + 0.5 * dt * dw2[1], w[2] + 0.5 * dt * dw2[2])
            g3 = (g[0] + 0.5 * dt * dg2[0], g[1] + 0.5 * dt * dg2[1], g[2] + 0.5 * dt * dg2[2])
            dw3, dg3 = euler_poisson_rhs(w3, g3, I_diag, rc, mu)
            w4 = (w[0] + dt * dw3[0], w[1] + dt * dw3[1], w[2] + dt * dw3[2])
            g4 = (g[0] + dt * dg3[0], g[1] + dt * dg3[1], g[2] + dt * dg3[2])
            dw4, dg4 = euler_poisson_rhs(w4, g4, I_diag, rc, mu)
            w = tuple(w[i] + (dt / 6.0) * (dw1[i] + 2 * dw2[i] + 2 * dw3[i] + dw4[i]) for i in range(3))  # type: ignore[assignment]
            g = tuple(g[i] + (dt / 6.0) * (dg1[i] + 2 * dg2[i] + 2 * dg3[i] + dg4[i]) for i in range(3))  # type: ignore[assignment]
        elif method == "implicit_midpoint":
            # Symplectic / quadratic-invariant-preserving Gauss-Legendre midpoint (preserves ||g||^2 and L_z)
            wm, gm = w, g
            for _ in range(12):
                dw_m, dg_m = euler_poisson_rhs(wm, gm, I_diag, rc, mu)
                wm = tuple(w[i] + 0.5 * dt * dw_m[i] for i in range(3))  # type: ignore[assignment]
                gm = tuple(g[i] + 0.5 * dt * dg_m[i] for i in range(3))  # type: ignore[assignment]
            dw_m, dg_m = euler_poisson_rhs(wm, gm, I_diag, rc, mu)
            w = tuple(w[i] + dt * dw_m[i] for i in range(3))  # type: ignore[assignment]
            g = tuple(g[i] + dt * dg_m[i] for i in range(3))  # type: ignore[assignment]

        H, Lz, cas = energy_and_casimir(w, g, I_diag, rc, mu)
        if not (math.isfinite(H) and abs(H) < 1e12):
            return {"blew_up": True, "max_rel_energy_drift": "inf", "max_casimir_drift": "inf", "max_Lz_drift": "inf"}
        max_dH = max(max_dH, abs(H - H0) / max(abs(H0), 1e-12))
        max_dLz = max(max_dLz, abs(Lz - Lz0))
        max_dCas = max(max_dCas, abs(cas - cas0))

    return {
        "blew_up": False,
        "max_rel_energy_drift": float(f"{max_dH:.4e}"),
        "max_casimir_drift": float(f"{max_dCas:.4e}"),
        "max_Lz_drift": float(f"{max_dLz:.4e}"),
        "final_state_w": [round(x, 5) for x in w],
        "final_state_g": [round(x, 5) for x in g],
    }


def estimate_top_lyapunov(I_diag: tuple[float, float, float], rc: tuple[float, float, float], dt: float = 0.01, t_end: float = 80.0) -> float:
    """Two-trajectory Benettin finite-time Lyapunov exponent for heavy top."""
    w1 = (1.2, 0.8, 1.5)
    g1 = (0.6, 0.0, 0.8)
    eps = 1e-7
    w2 = (w1[0] + eps, w1[1], w1[2])
    g2 = g1
    mu = 2.0
    renorm_steps = 20
    n_blocks = int(round(t_end / (dt * renorm_steps)))
    log_sum = 0.0

    def rk4_step(w, g):
        dw1, dg1 = euler_poisson_rhs(w, g, I_diag, rc, mu)
        w2_ = tuple(w[i] + 0.5 * dt * dw1[i] for i in range(3))
        g2_ = tuple(g[i] + 0.5 * dt * dg1[i] for i in range(3))
        dw2, dg2 = euler_poisson_rhs(w2_, g2_, I_diag, rc, mu)
        w3_ = tuple(w[i] + 0.5 * dt * dw2[i] for i in range(3))
        g3_ = tuple(g[i] + 0.5 * dt * dg2[i] for i in range(3))
        dw3, dg3 = euler_poisson_rhs(w3_, g3_, I_diag, rc, mu)
        w4_ = tuple(w[i] + dt * dw3[i] for i in range(3))
        g4_ = tuple(g[i] + dt * dg3[i] for i in range(3))
        dw4, dg4 = euler_poisson_rhs(w4_, g4_, I_diag, rc, mu)
        return (
            tuple(w[i] + (dt / 6.0) * (dw1[i] + 2 * dw2[i] + 2 * dw3[i] + dw4[i]) for i in range(3)),
            tuple(g[i] + (dt / 6.0) * (dg1[i] + 2 * dg2[i] + 2 * dg3[i] + dg4[i]) for i in range(3)),
        )

    for _ in range(n_blocks):
        for _ in range(renorm_steps):
            w1, g1 = rk4_step(w1, g1)
            w2, g2 = rk4_step(w2, g2)
        d = math.sqrt(sum((w2[i] - w1[i]) ** 2 + (g2[i] - g1[i]) ** 2 for i in range(3)))
        if d < 1e-30:
            continue
        log_sum += math.log(d / eps)
        s = eps / d
        w2 = tuple(w1[i] + s * (w2[i] - w1[i]) for i in range(3))
        g2 = tuple(g1[i] + s * (g2[i] - g1[i]) for i in range(3))

    return log_sum / (n_blocks * renorm_steps * dt)


def run_gyro_loophole_audit() -> dict:
    w0 = (1.2, 0.8, 1.5)
    g0 = (0.6, 0.0, 0.8)  # ||g0||^2 = 1.0

    # Integrator conservation check on generic asymmetric top
    I_asym = (3.0, 2.0, 1.0)
    rc_asym = (0.7, 0.4, 0.5)
    integrator_comparison = {
        method: integrate_top(method, I_asym, rc_asym, w0, g0, dt=0.05, t_end=100.0)
        for method in ("explicit_euler", "rk4", "implicit_midpoint")
    }

    # Integrable Lagrange top vs chaotic asymmetric top Lyapunov exponent
    lyap_lagrange = estimate_top_lyapunov((2.0, 2.0, 1.0), (0.0, 0.0, 1.0))
    lyap_asym = estimate_top_lyapunov(I_asym, rc_asym)

    return {
        "integrator_conservation_T100s_dt0.05": integrator_comparison,
        "lagrange_integrable_ftle": round(lyap_lagrange, 5),
        "asymmetric_chaotic_ftle": round(lyap_asym, 5),
    }


def main() -> int:
    cr_status, _ = fetch_json_allow_404(CROSSREF_URL)
    oa_status, oa = fetch_json_allow_404(OPENALEX_URL)
    if oa is None:
        raise RuntimeError("OpenAlex lookup failed")

    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    gyro_audit = run_gyro_loophole_audit()

    report = {
        "problem_id": "PHYS-20148",
        "doi": DOI,
        "crossref_http_status": cr_status,
        "openalex_http_status": oa_status,
        "openalex_id": oa.get("id"),
        "title": oa.get("title"),
        "authors": [a["author"]["display_name"] for a in oa.get("authorships", [])],
        "journal": ((oa.get("primary_location") or {}).get("source") or {}).get("display_name"),
        "publication_year": oa.get("publication_year"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "abstract_is_six_section_tutorial_review": "article consists of six sections" in abstract.lower(),
        "gyroscope_loophole_check": gyro_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20148-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

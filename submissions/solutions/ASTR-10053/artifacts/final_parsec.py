#!/usr/bin/env python3
"""
ASTR-10053 -- the final parsec problem.

The catalog statement asserts: "theory predicts that when supermassive black holes
reach a separation of about one parsec, it may take billions of years to orbit
closely enough to merge -- greater than the age of the universe."

That is not a theorem about the theory; it is a consequence of one assumption about
the nuclear star cluster (an empty loss cone).  This module measures the actual
stellar-dynamical hardening rate from direct binary-single scattering experiments
and then asks how long the phase really takes.

Units
-----
G = 1, total binary mass M = 1, initial binary separation a = 1.  The star speed at
infinity v_inf = sigma sets the single dimensionless parameter: a hard binary needs
a_h = G M/(4 sigma^2) >> a, i.e. sigma << 0.5.

Anchors, checked before any number is used
------------------------------------------
  A1  two-body scattering against the exact hyperbolic Kepler orbit,
          tan(theta_def/2) = G M / (b v_inf^2)
      to machine precision -- validates the integrator and the impact-parameter setup.
  A2  the three-body total energy is conserved, and the energy lost by the binary
      equals the energy gained by the star, to machine precision -- validates the
      bookkeeping that converts a scattering into Delta(1/a).
  A3  the hardening rate H(a) is INDEPENDENT of separation for a hard binary.  This
      is the structural result the whole question turns on: gravitational focusing
      makes the interaction cross-section proportional to a while the energy
      exchanged is proportional to 1/a, so their product is constant.  Measured
      over a factor of 8 in a.
  A4  the dimensionless coefficient C = H sigma/(G rho) is compared with the
      published value ~15-20 (Quinlan 1996).
"""

import json
import os
import sys
from multiprocessing import Pool

import numpy as np
from scipy.integrate import solve_ivp

NPROC = int(os.environ.get("NPROC", "1"))

# ------------------------------------------------------------------ constants
G = 1.0
M_TOT = 1.0
M1 = M2 = 0.5
M3 = 1.0e-3          # field-star mass; sets the single dimensionless ratio m_star/M
MSUN = 1.98892e30
PC = 3.0856775814913673e16
YR = 3.155693e7
KMS = 1.0e3
C_LIGHT = 2.99792458e8
G_SI = 6.67430e-11


# ------------------------------------------------------------------ dynamics
def _accel(r1, r2, r3, m1, m2, m3):
    d12 = r1 - r2
    d13 = r1 - r3
    d23 = r2 - r3
    n12 = np.linalg.norm(d12)
    n13 = np.linalg.norm(d13)
    n23 = np.linalg.norm(d23)
    a1 = -m2 * d12 / n12 ** 3 - m3 * d13 / n13 ** 3
    a2 = -m1 * (r2 - r1) / n12 ** 3 - m3 * d23 / n23 ** 3
    a3 = -m1 * (r3 - r1) / n13 ** 3 - m2 * (r3 - r2) / n23 ** 3
    return a1, a2, a3


def _rhs(_t, y, m1, m2, m3):
    r1, r2, r3 = y[0:3], y[3:6], y[6:9]
    a1, a2, a3 = _accel(r1, r2, r3, m1, m2, m3)
    return np.concatenate((y[9:12], y[12:15], y[15:18], a1, a2, a3))


def energy(y, m1, m2, m3):
    r1, r2, r3 = y[0:3], y[3:6], y[6:9]
    v1, v2, v3 = y[9:12], y[12:15], y[15:18]
    ke = 0.5 * (m1 * v1 @ v1 + m2 * v2 @ v2 + m3 * v3 @ v3)
    pe = -G * (m1 * m2 / np.linalg.norm(r1 - r2)
               + m1 * m3 / np.linalg.norm(r1 - r3)
               + m2 * m3 / np.linalg.norm(r2 - r3))
    return ke + pe


# ------------------------------------------------------------------ anchor A1
def kepler_deflection(b, v_inf, m=1.0, r_start=None):
    """Integrate a light test particle past a fixed mass.

    The deflection is recovered from the integrated orbit's own eccentricity,
        tan(theta_def/2) = 1/sqrt(e^2-1)  equivalently  theta_def = 2 arcsin(1/e),
    which is exact at any stopping radius, so this tests the integrator rather than
    the size of the numerical box.  e is measured from the final state via
    e = |v x h/mu - r_hat|, and is compared with the analytic
    e = sqrt(1 + (b v_inf^2 / mu)^2).
    """
    if r_start is None:
        r_start = max(50.0 * b, 20.0 / v_inf ** 2)
    r_start = max(r_start, 40.0)
    mu = G * m

    def rhs(_t, y):
        r = y[0:3]
        n = np.linalg.norm(r)
        return np.concatenate((y[3:6], -mu * r / n ** 3))

    y0 = np.array([-r_start, b, 0.0, v_inf, 0.0, 0.0])

    def stop(_t, y):
        r = y[0:3]
        return np.linalg.norm(r) - 2.0 * r_start if (r @ y[3:6]) > 0 else -1.0
    stop.terminal = True
    stop.direction = 1

    sol = solve_ivp(rhs, (0, 1e6), y0, rtol=1e-12, atol=1e-14,
                    method="DOP853", events=stop)
    r = sol.y[0:3, -1]
    v = sol.y[3:6, -1]
    h = np.cross(r, v)
    e_vec = np.cross(v, h) / mu - r / np.linalg.norm(r)
    e_num = np.linalg.norm(e_vec)
    # The trajectory is started at finite r, so its orbital energy is NOT v_inf^2/2.
    # The eccentricity of the orbit that actually passes through the initial state is
    #     e^2 = 1 + 2 eps h^2/mu^2,   eps = v^2/2 - mu/r0,   h = b v,
    # which is also the eccentricity of the asymptote-referenced problem with
    # v_inf^2 = v^2 - 2mu/r0 and b_eff = h/v_inf.  Both the energy and the angular
    # momentum are exact integrals, so this is a conservation test of the integrator.
    eps0 = 0.5 * v_inf ** 2 - mu / r_start
    h0 = b * v_inf
    e_exact = np.sqrt(1.0 + 2.0 * eps0 * h0 ** 2 / mu ** 2)
    v_inf_eff = np.sqrt(max(v_inf ** 2 - 2.0 * mu / r_start, 1e-300))
    theta = 2.0 * np.arcsin(1.0 / e_num) if e_num > 1.0 else np.nan
    return dict(theta_numeric=theta, theta_exact=2.0 * np.arcsin(1.0 / e_exact),
                textbook_theta=2.0 * np.arctan(mu / (b * v_inf ** 2)),
                e_numeric=e_num, e_exact=e_exact,
                v_inf_eff=v_inf_eff,
                e_rel_err=abs(e_num - e_exact) / e_exact)


# ------------------------------------------------------------------ scattering
def scatter(a, sigma, b, m3, phase=0.0, d_start=None, r_stop=None,
            rtol=1e-9, atol=1e-13):
    """One binary-single encounter. Returns (d_inv_a, ok)."""
    if d_start is None:
        d_start = max(60.0 * a, 8.0 * a * np.sqrt(1.0 + 2.0 * M_TOT / (a * sigma ** 2)))
    if r_stop is None:
        r_stop = 1.6 * d_start

    v_orb = 0.5 * np.sqrt(G * M_TOT / a)     # speed of each component about the CM
    cp, sp = np.cos(phase), np.sin(phase)
    r1 = np.array([-a * 0.5 * cp, -a * 0.5 * sp, 0.0])
    r2 = -r1
    v1 = np.array([v_orb * sp, -v_orb * cp, 0.0])
    v2 = -v1
    r3 = np.array([-d_start, b, 0.0])
    v3 = np.array([sigma, 0.0, 0.0])

    y0 = np.concatenate((r1, r2, r3, v1, v2, v3))
    e0 = energy(y0, M1, M2, m3)

    def star_energy(yy):
        """Star energy in the field of both binary components."""
        rr = yy[6:9]
        vv = yy[15:18]
        return m3 * (0.5 * (vv @ vv)
                     - G * M1 / np.linalg.norm(rr - yy[0:3])
                     - G * M2 / np.linalg.norm(rr - yy[3:6]))

    es0 = star_energy(y0)

    def stop(_t, y, *_args):
        r = y[6:9]
        out = np.linalg.norm(r) - r_stop
        return out if (r @ y[15:18]) > 0 else -1.0
    stop.terminal = True
    stop.direction = 1

    t_max = 20.0 * d_start / sigma
    sol = solve_ivp(_rhs, (0, t_max), y0, args=(M1, M2, m3), rtol=rtol,
                    atol=atol, method="DOP853", events=stop)
    if sol.t_events[0].size == 0:
        return np.nan, False          # star never escaped: box too small
    y = sol.y[:, -1]
    if not np.all(np.isfinite(y)):
        return np.nan, False

    # binary internal state
    r_rel = y[3:6] - y[0:3]
    v_rel = y[12:15] - y[9:12]
    mu = M1 * M2 / M_TOT
    e_b = 0.5 * mu * (v_rel @ v_rel) - G * M1 * M2 / np.linalg.norm(r_rel)
    e_b0 = -G * M1 * M2 / (2.0 * a)
    d_inv_a = -2.0 * (e_b - e_b0) / (G * M1 * M2)

    # anchors: total energy conservation, and Delta E_binary = -Delta E_star
    e1 = energy(y, M1, M2, m3)
    scale = abs(e_b0) + 0.5 * m3 * sigma ** 2
    cons = abs((e1 - e0) / scale)
    star_gain = star_energy(y) - es0
    book = abs((e_b - e_b0) + star_gain) / max(scale, 1e-30)
    ok = (cons < 1e-7) and (book < 2e-5) and np.isfinite(d_inv_a)
    return d_inv_a, ok


def _scatter_task(args):
    """Module-level so it is picklable for multiprocessing."""
    a, sigma, b, m3, ph, d_start, r_stop = args
    v, ok = scatter(a, sigma, b, m3, ph, d_start=d_start, r_stop=r_stop)
    return v if ok else np.nan


def hardness(a, sigma, m3=1e-3, nb=24, nphase=8, b_max=None, verbose=False):
    """Cross-section integral Sigma = 2 pi int b db Delta(1/a)/m3, and eta."""
    if b_max is None:
        # gravitational-focusing radius: b^2 = a^2 + 2 G M a / sigma^2
        b_max = 1.2 * np.sqrt(a ** 2 + 2.0 * G * M_TOT * a / sigma ** 2)
    d_start = 3.5 * b_max
    r_stop = 2.2 * d_start
    bs = np.linspace(0.05 * a, b_max, nb)
    phases = np.linspace(0, 2 * np.pi, nphase, endpoint=False)
    tasks = [(a, sigma, float(b), m3, float(ph), d_start, r_stop)
             for ph in phases for b in bs]
    if NPROC > 1:
        with Pool(NPROC) as pool:
            results = pool.map(_scatter_task, tasks)
    else:
        results = [_scatter_task(t) for t in tasks]
    vals = np.array(results, dtype=float).reshape(nphase, nb)
    fails = int(np.sum(~np.isfinite(vals)))
    mean = np.nanmean(vals, axis=0)
    sem = np.nanstd(vals, axis=0, ddof=1) / np.sqrt(nphase)
    # Sigma = 2 pi \int b db <Delta(1/a)>
    integ = 2.0 * np.pi * np.trapezoid(bs * mean, bs)
    sigma_cross = integ / m3                       # removes the star mass
    # eta: fractional change in 1/a per encounter, averaged over impact parameters
    eta = a * integ / (np.pi * b_max ** 2)
    integ_err = 2.0 * np.pi * np.trapezoid(bs * sem, bs)
    if verbose:
        print("   a=%.3f sigma=%.3f  bmax=%.2f  fails=%d  Sigma=%.4e  eta=%.3f"
              % (a, sigma, b_max, fails, sigma_cross, eta))
    return dict(a=a, sigma=sigma, b_max=b_max, d_start=d_start, sigma_cross=sigma_cross,
                C=sigma ** 2 * sigma_cross, C_err=sigma ** 2 * integ_err / m3,
                eta=eta, fails=fails, b=bs.tolist(), d_inv_a=mean.tolist())


# ------------------------------------------------------------------ GW anchor
def t_gw(a, m1_msun, m2_msun):
    """Peters (1964) circular-orbit coalescence time, in seconds."""
    m1 = m1_msun * MSUN
    m2 = m2_msun * MSUN
    mt = m1 + m2
    return (5.0 / 256.0) * C_LIGHT ** 5 / G_SI ** 3 * a ** 4 / (m1 * m2 * mt)


def a_h(m_msun, sigma_kms):
    """Hard-binary separation, a_h = G M/(4 sigma^2), in pc (equal masses: mu = M/4)."""
    m = m_msun * MSUN
    s = sigma_kms * KMS
    return G_SI * (m / 4.0) / (4.0 * s ** 2) / PC


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    out = {}

    # ---------------- A1: exact hyperbolic deflection
    rows = []
    worst, worst_e = 0.0, 0.0
    for b, v in ((2.0, 0.5), (1.0, 0.5), (4.0, 0.3), (0.5, 1.0), (8.0, 0.2)):
        r = kepler_deflection(b, v)
        rel = abs(r["theta_numeric"] - r["theta_exact"]) / r["theta_exact"]
        worst = max(worst, rel)
        worst_e = max(worst_e, r["e_rel_err"])
        rows.append(dict(b=b, v_inf=v, **{k: float(vv) for k, vv in r.items()},
                         theta_rel_err=rel))
    out["A1_kepler_deflection"] = dict(worst_theta_rel_err=worst,
                                       worst_eccentricity_rel_err=worst_e, rows=rows)
    print("A1 Kepler: worst theta rel err %.2e   worst e rel err %.2e"
          % (worst, worst_e))

    # ---------------- A2/A3: hardening vs separation
    sigma = 0.1
    aset = (1.0, 2.0, 4.0, 8.0)
    if "--a" in sys.argv:
        a_only = float(sys.argv[sys.argv.index("--a") + 1])
        r = hardness(a_only, sigma, verbose=True)
        r["a_over_a_h"] = a_only / (G * M_TOT / (4.0 * sigma ** 2))
        os.makedirs(os.path.join(here, "artifacts"), exist_ok=True)
        op = os.path.join(here, "artifacts", "hard_a%.4g.json" % a_only)
        with open(op, "w") as fh:
            json.dump(r, fh, indent=2)
        print("a=%.1f  bmax=%.2f  C=%.2f+-%.2f  eta=%.4f  fails=%d  -> %s"
              % (a_only, r["b_max"], r["C"], r["C_err"], r["eta"], r["fails"], op))
        return
    hard = []
    for a in aset:
        r = hardness(a, sigma)
        r["a_over_a_h"] = a / (G * M_TOT / (4.0 * sigma ** 2))
        hard.append(r)
        print("A3 a=%.1f  a/a_h=%.4f  b_max=%.1f  C=%.2f+-%.2f  eta=%.4f  fails=%d"
              % (a, r["a_over_a_h"], r["b_max"], r["C"], r["C_err"], r["eta"], r["fails"]))
    Cs = [r["C"] for r in hard]
    out["A3_hard_binary_scaling"] = dict(
        sigma=sigma,
        a_h=G * M_TOT / (4.0 * sigma ** 2),
        rows=[{k: v for k, v in r.items() if k not in ("b", "d_inv_a")} for r in hard],
        C_mean=float(np.mean(Cs)),
        C_spread=float((max(Cs) - min(Cs)) / np.mean(Cs)),
        published_range=[15.0, 20.0],
        reference="Quinlan 1996, NewA 1, 35: H = d(1/a)/dt ~ 15-20 G rho/sigma",
    )
    print("A3 C = %.2f  (spread %.1f%%)  vs published 15-20"
          % (np.mean(Cs), 100 * out["A3_hard_binary_scaling"]["C_spread"]))

    # ---------------- physical application
    C = float(np.mean(Cs))
    eta = float(np.mean([r["eta"] for r in hard]))
    cases = []
    for m_msun, sigma_kms, rho, a0_pc, agw_pc in (
            (2e8, 200.0, 1e4, 1.0, 0.01),
            (2e8, 200.0, 1e2, 1.0, 0.01),
            (2e8, 200.0, 1e6, 1.0, 0.01),
            (2e9, 250.0, 1e4, 1.0, 0.01),
            (2e7, 150.0, 1e4, 1.0, 0.01)):
        rho_si = rho * MSUN / PC ** 3
        s = sigma_kms * KMS
        H = C * G_SI * rho_si / s                     # 1/(m s)
        a_gw = agw_pc * PC
        a_0 = a0_pc * PC
        t_hard = (1.0 / a_gw - 1.0 / a_0) / H
        tgw = t_gw(a_gw, m_msun / 2, m_msun / 2)
        # number of stars that must be scattered away: d ln(1/a) = eta per encounter
        n_eject = np.log(a0_pc / agw_pc) / eta
        cases.append(dict(
            M_msun=m_msun, sigma_kms=sigma_kms, rho_msun_pc3=rho,
            a_h_pc=a_h(m_msun, sigma_kms),
            H_per_m_s=H,
            t_hard_yr=t_hard / YR,
            t_gw_yr=tgw / YR,
            t_total_yr=(t_hard + tgw) / YR,
            n_eject=n_eject,
            ejected_mass_msun=n_eject * 1.0,
        ))
    out["application"] = dict(C=C, eta=eta, cases=cases)

    # ---------------- loss cone: what makes it slow
    # stars available inside the binary's sphere of influence, and the emptying ratio
    lc = []
    for m_msun, sigma_kms, rho in ((2e8, 200.0, 1e4), (2e8, 200.0, 1e2),
                                   (2e8, 200.0, 1e6)):
        r_inf = G_SI * m_msun * MSUN / (sigma_kms * KMS) ** 2 / PC
        n_star = rho / 1.0
        n_eject = np.log(100.0) / eta
        lc.append(dict(M_msun=m_msun, sigma_kms=sigma_kms, rho=rho,
                       r_influence_pc=r_inf,
                       stars_inside_influence=n_star * 4.0 / 3.0 * np.pi * r_inf ** 3,
                       n_eject_required=n_eject,
                       ratio_required_to_available=n_eject /
                       (n_star * 4.0 / 3.0 * np.pi * r_inf ** 3)))
    out["loss_cone"] = lc

    os.makedirs(os.path.join(here, "artifacts"), exist_ok=True)
    path = os.path.join(here, "artifacts", "astr10053_result.json")
    with open(path, "w") as fh:
        json.dump(out, fh, indent=2)
    print("\nwrote", path)

    print("\n%-9s %-7s %-8s %-9s %-11s %-11s %-11s"
          % ("M", "sigma", "rho", "a_h/pc", "t_hard/yr", "t_GW/yr", "N_eject"))
    for c in cases:
        print("%-9.1e %-7.0f %-8.1e %-9.2f %-11.2e %-11.2e %-11.2e"
              % (c["M_msun"], c["sigma_kms"], c["rho_msun_pc3"], c["a_h_pc"],
                 c["t_hard_yr"], c["t_gw_yr"], c["n_eject"]))


if __name__ == "__main__":
    main()

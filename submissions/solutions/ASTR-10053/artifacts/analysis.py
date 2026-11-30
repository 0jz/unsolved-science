#!/usr/bin/env python3
"""
ASTR-10053 -- the merger timescale of a supermassive black hole binary.

Reads the scattering-derived hardening coefficient C = H sigma/(G rho) from
artifacts/astr10053_result.json (written by final_parsec.py) and turns it into a
merger time from a = 1 pc.

Two rates act on the semi-major axis a:

  stellar scattering   da/dt = -H a^2,        H = C G rho / sigma
  gravitational waves  da/dt = -K a^-3,       K = (64/5) G^3 m1 m2 M / c^5

Both are exact in the hard-binary, circular-orbit limit.  The total time is the
integral of the reciprocal of their sum.  In terms of u = 1/a the integrand is
exactly integrable:

  t = int_{1/a0}^{1/af} du / (H + K u^5)

The K u^5 term alone gives a^4/(4K) = (5/256) c^5 a^4/(G^3 m1 m2 M), i.e. Peters
(1964); the H term alone gives (1/a - 1/a0)/H.  The crossover a^5 = K/H is where
the two contributions are equal.

Anchor: the pure-GW branch is checked against the closed-form Peters time.
"""

import glob
import json
import os
import sys

import numpy as np
from scipy.integrate import quad

G = 6.67430e-11
C_LIGHT = 2.99792458e8
MSUN = 1.98892e30
PC = 3.0856775814913673e16
YR = 3.155693e7
KMS = 1.0e3

HUBBLE_YR = 13.8e9
M_TOT_CODE = 1.0

HERE = os.path.dirname(os.path.abspath(__file__))


def peters_time(a, m1_msun, m2_msun):
    """Circular-orbit coalescence time (Peters 1964), seconds."""
    m1, m2 = m1_msun * MSUN, m2_msun * MSUN
    return (5.0 / 256.0) * C_LIGHT ** 5 / G ** 3 * a ** 4 / (m1 * m2 * (m1 + m2))


def hardening_H(C, rho_msun_pc3, sigma_kms):
    """d(1/a)/dt = H, in 1/(m s)."""
    return C * G * (rho_msun_pc3 * MSUN / PC ** 3) / (sigma_kms * KMS)


def gw_K(M_msun):
    """da/dt = -K/a^3, in m^4/s, for equal components of a total mass M."""
    m1 = m2 = 0.5 * M_msun * MSUN
    return (64.0 / 5.0) * G ** 3 * m1 * m2 * (M_msun * MSUN) / C_LIGHT ** 5


def total_time(a0, af, H, K):
    """int da/(H a^2 + K a^-3), seconds.

    With u = 1/a this is int du/(H + K u^5).  Rescaling by the crossover
    u_c = (H/K)^(1/5), i.e. w = u/u_c = a_c/a, gives

        t = (a_c/H) int_{a_c/a0}^{a_c/af} dw/(1 + w^5),

    whose integrand is smooth and decays as w^-5, so quad resolves it.  A linear
    grid in u spans 10^-17 to 1e9 and resolves none of this.
    """
    if H <= 0.0:
        return (a0 ** 4 - af ** 4) / (4.0 * K)
    if K <= 0.0:
        return (1.0 / af - 1.0 / a0) / H
    a_c = (K / H) ** 0.2
    w0, w1 = a_c / a0, a_c / af
    w_hi = min(w1, 1.0e4)
    # w = exp(y): the integrand becomes exp(y)/(1+exp(5y)), which decays like
    # exp(-4y) and is resolved by quad.  Quadrature directly in w fails badly,
    # because the integrand sits in a 10^-5-wide neighbourhood of w ~ 1 inside
    # an interval of width 1e6, and the adaptive rule only ever samples zeros.
    val = quad(lambda y: np.exp(y) / (1.0 + np.exp(5.0 * y)),
               np.log(w0), np.log(w_hi), limit=500)[0]
    if w1 > w_hi:
        val += 1.0 / (4.0 * w_hi ** 4)
    return val / (a_c * H)


def a_h_pc(M_msun, sigma_kms):
    """Hard-binary separation, a_h = G mu/(4 sigma^2) with mu = M/4."""
    return G * (M_msun * MSUN / 4.0) / (4.0 * (sigma_kms * KMS) ** 2) / PC


def rho_for_time(M_msun, sigma_kms, C, target_yr, a0=1.0 * PC, af=1e-9 * PC):
    """Density at which the total merger time equals target_yr (bisection)."""
    K = gw_K(M_msun)
    lo, hi = 1e-1, 1e9
    for _ in range(200):
        mid = np.sqrt(lo * hi)
        t = total_time(a0, af, hardening_H(C, mid, sigma_kms), K)
        if t / YR > target_yr:
            lo = mid
        else:
            hi = mid
    return np.sqrt(lo * hi)


def main():
    shards = []
    for p in sorted(glob.glob(os.path.join(HERE, "artifacts", "hard_a*.json"))):
        with open(p) as fh:
            shards.append(json.load(fh))
    shards.sort(key=lambda r: r["a"])

    C_meas = float(np.mean([r["C"] for r in shards])) if shards else None
    C_spread = (max(r["C"] for r in shards) - min(r["C"] for r in shards)) \
        if shards else None
    eta = float(np.mean([r["eta"] for r in shards])) if shards else None
    C_lit = 15.0

    a_h_code = M_TOT_CODE / (4.0 * 0.1 ** 2)   # code units: G = M = 1, sigma = 0.1
    print("scattering measurements (G = M = 1, a = 1, sigma = 0.1, m_star = 1e-3):")
    for r in shards:
        r["a_over_a_h"] = r["a"] / a_h_code
        print("   a=%-4.1f a/a_h=%-7.3f b_max=%-6.2f  C=%6.2f +- %5.2f  eta=%.4f  fails=%d/%d"
              % (r["a"], r["a_over_a_h"], r["b_max"], r["C"], r["C_err"],
                 r["eta"], r["fails"], r.get("nphase", 8) * r.get("nb", 24)))
    if shards:
        print("   mean C = %.2f, max-min spread = %.2f (%.1f%%), mean eta = %.5f"
              % (C_meas, C_spread, 100 * C_spread / C_meas, eta))
    print("   literature C = %.0f (Quinlan 1996)\n" % C_lit)

    a0 = 1.0 * PC
    af = 1e-9 * PC

    # ---- anchor: pure-GW branch against the closed form
    K = gw_K(2e8)
    t_num = total_time(a0, af, 0.0, K)
    t_exact = peters_time(a0, 1e8, 1e8)
    print("anchor  pure-GW branch vs Peters closed form: %.6e vs %.6e  rel %.2e"
          % (t_num, t_exact, abs(t_num - t_exact) / t_exact))
    t_star = total_time(a0, af, hardening_H(C_lit, 1e4, 200.0), 0.0)
    t_exact2 = (1.0 / af - 1.0 / a0) / hardening_H(C_lit, 1e4, 200.0)
    print("anchor  pure-stellar branch vs (1/af-1/a0)/H:  rel %.2e\n"
          % (abs(t_star - t_exact2) / t_exact2))

    rows = []
    print("%-9s %-6s %-8s %-8s %-9s %-11s %-11s %-9s"
          % ("M", "sigma", "rho", "a_h/pc", "a_gw/pc", "t_total/yr", "t_GW(1pc)/yr", "t/H0"))
    for M, sig, rho in ((2e8, 200.0, 1e4), (2e8, 200.0, 1e3), (2e8, 200.0, 1e2),
                        (2e8, 200.0, 1e6), (2e9, 250.0, 1e4), (2e7, 150.0, 1e4)):
        H = hardening_H(C_lit, rho, sig)
        K = gw_K(M)
        t = total_time(a0, af, H, K) / YR
        t_gw1 = peters_time(a0, M / 2, M / 2) / YR
        a_gw = (K / H) ** 0.2 / PC
        rows.append(dict(M_msun=M, sigma_kms=sig, rho=rho, a_h_pc=a_h_pc(M, sig),
                         a_gw_pc=a_gw, t_total_yr=t, t_gw_only_1pc_yr=t_gw1,
                         ratio_to_hubble=t / HUBBLE_YR))
        print("%-9.1e %-6.0f %-8.0e %-8.2f %-9.4f %-11.3e %-11.3e %-9.2e"
              % (M, sig, rho, a_h_pc(M, sig), a_gw, t, t_gw1, t / HUBBLE_YR))

    # ---- the density below which the statement's claim is true
    thr = []
    print()
    for M, sig in ((1e6, 50.0), (1e7, 100.0), (2e8, 200.0), (2e9, 250.0)):
        r_star = rho_for_time(M, sig, C_lit, HUBBLE_YR)
        thr.append(dict(M_msun=M, sigma_kms=sig, rho_star_msun_pc3=r_star))
        print("M=%.0e sigma=%.0f : merger takes > 13.8 Gyr only if rho < %.2e Msun/pc^3"
              % (M, sig, r_star))

    out = dict(pure_gw_anchor=dict(numeric=t_num, peters=t_exact),
               C_literature=C_lit, C_measured=C_meas, C_spread=C_spread, eta=eta,
               scattering=[{k: r[k] for k in ("a", "a_over_a_h", "b_max", "C",
                                              "C_err", "eta", "fails")}
                           for r in shards],
               hubble_yr=HUBBLE_YR, cases=rows, statement_true_below=thr)
    os.makedirs(os.path.join(HERE, "artifacts"), exist_ok=True)
    op = os.path.join(HERE, "artifacts", "astr10053_timescales.json")
    with open(op, "w") as fh:
        json.dump(out, fh, indent=2)
    print("\nwrote", op)


if __name__ == "__main__":
    main()

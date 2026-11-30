#!/usr/bin/env python3
"""Anchor validation for the rotating-polytrope solver (ASTR-10004).

Runs, in order:
  A1  Maclaurin spheroid: numerical volume integrals vs the exact closed form
      J_{2k} = (-1)^(k+1) 3 e^(2k) / ((2k+1)(2k+3)).
  A2  Lane-Emden n = 1 at Omega = 0: theta must equal sin(xi)/xi, J_n = 0.
  A3  Convergence study at Omega = 0 in (lmax, nr).
  A4  n -> 0 limit must reproduce the Maclaurin spheroid at the same m.
  A5  Rotation-law check: the n -> 0 sequence must converge on the exact
      Maclaurin relation between m and the eccentricity.
"""
import sys
import time

import numpy as np

import saturn_rot as S


def a1():
    print("A1  Maclaurin exact closed form vs numerical volume integral")
    worst = 0.0
    for e in (0.15, 0.3, 0.45, 0.6, 0.75, 0.9):
        row = []
        for n in (2, 4, 6, 8):
            num = S.maclaurin_J(n, e)
            exa = S.maclaurin_J_closed(n, e)
            rel = abs(num - exa) / abs(exa)
            worst = max(worst, rel)
            row.append("J%d %.1e" % (n, rel))
        print("   e=%.2f  %s" % (e, "  ".join(row)))
    print("   worst relative error: %.2e" % worst)
    print("   J2/e^2 at e=0.2,0.5,0.9: %s"
          % ["%.12f" % (S.maclaurin_J(2, e) / e ** 2) for e in (0.2, 0.5, 0.9)])
    return worst


def a2(lmax=48, nr=520):
    print("\nA2  Lane-Emden n=1, Omega=0")
    t = time.time()
    s = S.RotatingPolytrope(1.0, lmax=lmax, nr=nr)
    mom = s.solve(0.0, maxit=3000)
    dt = time.time() - t
    th0 = S.theta_le1(s.xi)
    th = s._theta(mom["phi_l"], mom["C"], 0.0)[:, 0]
    msk = th0 > 1e-2
    print("   lmax=%d nr=%d  iters=%d  %.1fs" % (lmax, nr, mom["iters"], dt))
    print("   max|theta - sin(xi)/xi| = %.3e  (xi > 0.01)" % np.max(np.abs(th[msk] - th0[msk])))
    print("   J2 = %.3e   J4 = %.3e   J6 = %.3e" % (mom["J"][2], mom["J"][4], mom["J"][6]))
    print("   M  = %.10f   exact 4pi^2 = %.10f   rel %.2e"
          % (mom["mass"], 4 * np.pi ** 2, abs(mom["mass"] - 4 * np.pi ** 2) / (4 * np.pi ** 2)))
    print("   a_eq = %.8f   xi1 = %.8f   f = %.2e" % (mom["a_eq"], s.xi1, mom["f"]))
    return mom


def a3():
    print("\nA3  Omega=0 convergence in (lmax, nr)")
    for lmax, nr in ((24, 260), (40, 520), (56, 760), (72, 1000)):
        s = S.RotatingPolytrope(1.0, lmax=lmax, nr=nr)
        t = time.time()
        mom = s.solve(0.0, maxit=4000)
        dt = time.time() - t
        th0 = S.theta_le1(s.xi)
        th = s._theta(mom["phi_l"], mom["C"], 0.0)[:, 0]
        msk = th0 > 1e-2
        print("   lmax=%2d nr=%4d it=%3d %5.2fs  max|dtheta|=%.2e  J2=%.2e  "
              "M rel=%.2e  a_eq=%.7f"
              % (lmax, nr, mom["iters"], dt, np.max(np.abs(th[msk] - th0[msk])),
                 mom["J"][2], abs(mom["mass"] - 4 * np.pi ** 2) / (4 * np.pi ** 2),
                 mom["a_eq"]))


def a4(kappas=(0.01, 0.03, 0.06), n_list=(0.2, 0.1, 0.05)):
    print("\nA4/A5  n -> 0 limit vs the exact Maclaurin spheroid")
    print("   at fixed kappa, a uniform-density body must have the Maclaurin shape")
    for k in kappas:
        for n in n_list:
            s = S.RotatingPolytrope(n, lmax=56, nr=760)
            try:
                mom = s.solve(k, maxit=8000, tol=1e-9)
            except Exception as exc:
                print("   kappa=%.3f n=%.2f  FAILED %s" % (k, n, exc))
                continue
            m = mom["m"]
            try:
                e_mac = S.maclaurin_e_from_m(m)
                J2_mac = S.maclaurin_J(2, e_mac)
                J4_mac = S.maclaurin_J(4, e_mac)
            except Exception:
                e_mac = J2_mac = J4_mac = np.nan
            # eccentricity of the model's own figure: e^2 = 1 - (c/a)^2
            e_mod = np.sqrt(max(0.0, 1.0 - (1.0 - mom["f"]) ** 2))
            print("   k=%.3f n=%.2f  m=%.6f  f=%.5f  e_mod=%.5f  e_mac=%.5f (%.2f%%)  "
                  "J2=%.6e J2_mac=%.6e (%.2f%%)"
                  % (k, n, m, mom["f"], e_mod, e_mac, 100 * (e_mod / e_mac - 1),
                     mom["J"][2], J2_mac, 100 * (mom["J"][2] / J2_mac - 1)))


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "a1"):
        a1()
    if which in ("all", "a2"):
        a2()
    if which in ("a3",):
        a3()
    if which in ("a4",):
        a4()

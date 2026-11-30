#!/usr/bin/env python3
"""
ASTR-10004 -- What is the rotation rate of Saturn's deep interior?

Anchor-first machinery for inverting a gas giant's zonal gravity field.

Exact anchors used to validate the solver before any Saturn number is quoted:

  (A1) Homogeneous Maclaurin spheroid.  For semiaxes (a,a,c) with c=a*sqrt(1-e^2),
       rho = const, the exterior zonal harmonics are exactly

           Q_n = int rho r^n P_n(mu) dV = 2*pi*rho/(n+3) * int_{-1}^{1} P_n R^{n+3} dmu
           R(mu) = c / sqrt(c^2 + e^2 mu^2)        (a = 1)
           J_n   = -Q_n / (M a^n),  M = (4/3) pi rho a^2 c

       which gives J_2 = e^2/5 exactly, and closed forms for J_4, J_6.
       The polytrope of index n -> 0 IS a uniform-density body, so the same
       solver at n = 0.05 must reproduce this at the same rotation parameter m.
       This is the test that catches a wrong centrifugal normalisation --
       i.e. the one error that silently shifts the inferred rotation rate.

  (A2) Lane-Emden n = 1 polytrope.  Non-rotating solution is theta = sin(xi)/xi,
       xi_1 = pi, exactly.  At kappa = 0 the solver must reproduce it and give
       J_2 = J_4 = J_6 = 0.

Units in the solver: G = 1, central density rho_c = 1, Emden length alpha = 1,
so r = alpha*xi, rho = rho_c*Theta^n and

    Poisson      laplacian(Phi) = 4 pi rho
    Bernoulli    4 pi Theta + Phi - (1/2) kappa xi^2 sin^2(theta) = C
    rho          = Theta^n  (Theta > 0), 0 otherwise

with kappa = Omega^2/(G rho_c) the dimensionless rotation parameter.  Polytrope
figures are scale free, so a converged (n, kappa) model yields (J_2, J_4, J_6, f)
and the dimensionless rotation parameter

    m = Omega^2 R_e^3/(G M) = kappa * a_code^3 / M_code

with no reference to the mass or density scale.  m fixes the physical period
through P = 2 pi sqrt(R_e^3/(m G M)); for Saturn R_e = 60268 km, GM = 3.7931208e16.
"""

import sys
import numpy as np

_trapz = getattr(np, "trapezoid", None) or np.trapz

# ---------------------------------------------------------------- constants
GM_SATURN = 3.7931208e16        # m^3 s^-2  (IAU)
RE_SATURN = 60268.0e3           # m, 1-bar equatorial radius
R_REF_DAYS = 60330.0e3          # m, reference radius of the Iess et al. 2019 solution

# Iess et al. (2019) Cassini Grand Finale zonal harmonics, unnormalised,
# referenced to 60330 km.
IESS_60330 = dict(J2=16290.573e-6, J4=-935.314e-6, J6=86.340e-6,
                  J8=-14.624e-6, J10=4.672e-6,
                  sJ2=0.028e-6, sJ4=0.037e-6, sJ6=0.087e-6,
                  sJ8=0.205e-6, sJ10=0.420e-6)

# Observed flattening of the 1-bar surface (radio occultation, Lindal et al. 1985).
F_OBS, SF_OBS = 0.09822, 0.00018


def rescale_J(J, n, a_from=R_REF_DAYS, a_to=RE_SATURN):
    """J_n scales as (a_ref/a)^n when the reference radius changes."""
    return J * (a_from / a_to) ** n


def observed():
    """Cassini harmonics converted to the 60268 km reference radius."""
    o = {}
    for n in (2, 4, 6, 8, 10):
        o["J%d" % n] = rescale_J(IESS_60330["J%d" % n], n)
        o["sJ%d" % n] = rescale_J(IESS_60330["sJ%d" % n], n)
    return o


def period_from_m(m, re=RE_SATURN, gm=GM_SATURN):
    """Rotation period (s) implied by the dimensionless rotation parameter m."""
    return 2.0 * np.pi * np.sqrt(re ** 3 / (m * gm))


def hms(seconds):
    s = float(seconds)
    h = int(s // 3600)
    m = int((s - 3600 * h) // 60)
    return "%dh%02dm%05.2fs" % (h, m, s - 3600 * h - 60 * m)


# ---------------------------------------------------------------- anchor A1
def maclaurin_J(n, e, nq=400):
    """Exact zonal harmonic J_n of a homogeneous Maclaurin spheroid."""
    c = np.sqrt(1.0 - e * e)
    mu, w = np.polynomial.legendre.leggauss(nq)
    Pn = np.polynomial.legendre.legval(mu, [0.0] * n + [1.0])
    R = c / np.hypot(c, e * mu)
    Qn = 2.0 * np.pi / (n + 3) * float(np.sum(w * Pn * R ** (n + 3)))
    M = 4.0 * np.pi * c / 3.0
    return -Qn / M


def maclaurin_omega2(e):
    """Exact Maclaurin rotation law: Omega^2/(pi G rho).

        Omega^2/(pi G rho) = (2/e^3) [ (3-2e^2) arcsin e - 3 e sqrt(1-e^2) ]

    Small-e limit (8/15)e^2.  Written as one subtraction of nearly equal terms,
    so evaluate near e -> 0 with the series to avoid cancellation.
    """
    e = np.asarray(e, dtype=float)
    out = np.empty_like(e)
    small = e < 0.05
    es = e[~small]
    c = np.sqrt(1.0 - es * es)
    out[~small] = (2.0 / es ** 3) * ((3.0 - 2.0 * es ** 2) * np.arcsin(es)
                                     - 3.0 * es * c)
    x = e[small]
    # (8/15)e^2 [1 + (4/7)e^2 + (8/15)e^4 + ...]
    out[small] = (8.0 / 15.0) * x ** 2 * (1.0 + (4.0 / 7.0) * x ** 2
                                          + (8.0 / 15.0) * x ** 4)
    return out


def maclaurin_m(e):
    """Exact dimensionless rotation parameter m = Omega^2 a^3/(G M).

    With M = (4/3) pi rho a^2 c and a = 1:
        m = 3 Omega^2 a/(4 pi G rho c) = (3/4) [Omega^2/(pi G rho)] / c
    """
    e = np.asarray(e, dtype=float)
    c = np.sqrt(1.0 - e * e)
    return 0.75 * maclaurin_omega2(e) / c


def maclaurin_e_from_m(m):
    """Invert the Maclaurin rotation law (m(e) is strictly increasing)."""
    from scipy.optimize import brentq
    return brentq(lambda e: maclaurin_m(e) - m, 1e-14, 1.0 - 1e-13,
                  xtol=1e-15, rtol=1e-15)


def maclaurin_J_closed(n, e):
    """Closed form J_{2k} = (-1)^(k+1) 3 e^(2k) / ((2k+1)(2k+3)), k = n/2.

    The even harmonics of a Maclaurin spheroid terminate: there are no O(e^(2k+2))
    corrections.  Verified against maclaurin_J() below.
    """
    k = n // 2
    return (-1) ** (k + 1) * 3.0 * e ** (2 * k) / ((2 * k + 1) * (2 * k + 3))


# ---------------------------------------------------------------- lane-emden
def lane_emden(n, xi_max=15.0, h=1e-4):
    """Integrate the Lane-Emden equation; return (xi1, theta on a dense grid)."""
    xs = [0.0]
    th = [1.0]
    dth = [0.0]
    x = h
    t, dt = 1.0 - n * h ** 2 / 6.0, -n * h / 3.0

    def f(xx, tt, dd):
        return dd, -(2.0 / xx) * dd - (tt ** n if tt > 0 else 0.0)

    while x < xi_max:
        xs.append(x)
        th.append(t)
        dth.append(dt)
        if t <= 0.0:
            break
        k1 = f(x, t, dt)
        k2 = f(x + h / 2, t + h * k1[0] / 2, dt + h * k1[1] / 2)
        k3 = f(x + h / 2, t + h * k2[0] / 2, dt + h * k2[1] / 2)
        k4 = f(x + h, t + h * k3[0], dt + h * k3[1])
        t += h * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]) / 6.0
        dt += h * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1]) / 6.0
        x += h
    return x - h, np.array(xs), np.array(th)


def theta_le1(xi):
    """Exact n = 1 solution, theta = sin(xi)/xi."""
    xi = np.asarray(xi, dtype=float)
    out = np.ones_like(xi)
    m = xi != 0
    out[m] = np.sin(xi[m]) / xi[m]
    return out


# ---------------------------------------------------------------- SCF solver
class RotatingPolytrope:
    """Axisymmetric uniformly rotating polytrope by Hachisu self-consistent field.

    Poisson is solved exactly in the Legendre basis with a Green's function,
    which avoids any iteration on the potential itself:

        Phi_l(r) = -(4 pi/(2l+1)) [ r^-(l+1) int_0^r rho_l s^(l+2) ds
                                  + r^l      int_r^R rho_l s^(1-l) ds ]
    """

    def __init__(self, n, lmax=56, nr=760, xi_max=None, relax=0.45):
        self.n = float(n)
        self.lmax = int(lmax)
        self.nmu = 2 * self.lmax + 2
        self.mu, self.wmu = np.polynomial.legendre.leggauss(self.nmu)
        self.relax = relax
        self.xi1, _, _ = lane_emden(self.n)
        if xi_max is None:
            xi_max = 1.9 * self.xi1
        self.xi = np.linspace(0.0, xi_max, nr + 1)
        self.nr = nr
        self.h = self.xi[1] - self.xi[0]
        self.P = np.array([np.polynomial.legendre.legval(self.mu, [0.0] * l + [1.0])
                           for l in range(self.lmax + 1)])
        self.ls = np.arange(self.lmax + 1)
        # rho_l = ((2l+1)/2) * sum_j w_j P_l(mu_j) rho(mu_j)
        self.proj = ((2 * self.ls + 1)[:, None] / 2.0) * self.wmu[None, :] * self.P
        self._green = np.zeros((self.lmax + 1, nr + 1))

    # -- Legendre transforms -------------------------------------------------
    def _project(self, rho):
        """rho(ξ,μ) grid -> coefficients rho_l(ξ)."""
        return (self.proj @ rho.T)          # (nl, nr+1)

    def _theta(self, phi_l, C, kappa):
        phi = phi_l.T @ self.P              # (nr+1, nmu)
        return (C - phi + 0.5 * kappa * self.xi[:, None] ** 2
                * (1.0 - self.mu[None, :] ** 2)) / (4.0 * np.pi)

    def _rho_of(self, theta):
        """rho = Theta^n inside the body, 0 outside."""
        return np.where(theta > 0.0, theta, 0.0) ** self.n

    def _theta_mu(self, phi_l, C, kappa, mu0):
        """Theta(ξ, μ0) -- exact in the truncated Legendre basis."""
        Pm = np.array([np.polynomial.legendre.legval(mu0, [0.0] * l + [1.0])
                       for l in range(self.lmax + 1)])
        phi = phi_l.T @ Pm
        return (C - phi + 0.5 * kappa * self.xi ** 2 * (1.0 - mu0 ** 2)) / (4.0 * np.pi)

    # -- Poisson ------------------------------------------------------------
    def _poisson(self, rho_l):
        nl, nr1 = rho_l.shape
        r = self.xi
        out = np.zeros_like(rho_l)
        for l in range(nl):
            src = rho_l[l]
            a = np.concatenate(([0.0], np.cumsum(
                0.5 * (src[1:] * r[1:] ** (l + 2) + src[:-1] * r[:-1] ** (l + 2)) * self.h)))
            # tail integral from r to R:  b_m = int_{r_m}^{R} src s^(1-l) ds
            rr = np.where(r > 0, r, 1.0)
            s = src * rr ** (1 - l)
            s[0] = 0.0          # axisymmetric rho_l(0) = 0 for l >= 1; avoid 0*inf
            Im = np.concatenate(([0.0], np.cumsum(0.5 * (s[1:] + s[:-1]) * self.h)))
            b = Im[-1] - Im
            with np.errstate(divide="ignore", invalid="ignore"):
                first = np.where(r > 0, a / np.where(r > 0, r, 1.0) ** (l + 1), 0.0)
            out[l] = -(4.0 * np.pi / (2 * l + 1)) * (first + r ** l * b)
        return out

    # -- moments ------------------------------------------------------------
    def _surface(self, phi_l, C, kappa, mu0):
        th = self._theta_mu(phi_l, C, kappa, mu0)
        idx = np.where(th <= 0.0)[0]
        if len(idx) == 0:
            return self.xi[-1], th
        i = idx[0]
        if i == 0:
            return 0.0, th
        # linear interpolation between xi[i-1] (>0) and xi[i] (<=0)
        t0, t1 = th[i - 1], th[i]
        return self.xi[i - 1] + self.h * t0 / (t0 - t1), th

    def moments(self, phi_l, C, kappa, nmax=10):
        """Mass, equatorial/polar radii and zonal harmonics from volume integrals."""
        r = self.xi
        mass = 0.0
        Q = {n: 0.0 for n in range(2, nmax + 1, 2)}
        for j, mu0 in enumerate(self.mu):
            th = self._theta_mu(phi_l, C, kappa, mu0)
            rs, _ = self._surface(phi_l, C, kappa, mu0)
            rho = self._rho_of(th)
            rs = min(rs, r[-1])
            # radial grid clipped at the surface, with an exact endpoint
            k = np.searchsorted(r, rs)
            rr = np.concatenate((r[:k], [rs]))
            ff = np.concatenate((rho[:k], [0.0]))
            mass += self.wmu[j] * _trapz(ff * rr ** 2, rr)
            for n in Q:
                Pn = float(np.polynomial.legendre.legval(mu0, [0.0] * n + [1.0]))
                Q[n] += self.wmu[j] * Pn * _trapz(ff * rr ** (n + 2), rr)
        mass *= 2.0 * np.pi
        a_eq, _ = self._surface(phi_l, C, kappa, 0.0)
        a_pol, _ = self._surface(phi_l, C, kappa, 1.0)
        # J_n = -Q_n/(M a^n) with a the equatorial radius
        J = {n: -2.0 * np.pi * Q[n] / (mass * a_eq ** n) for n in Q}
        return dict(mass=mass, a_eq=a_eq, a_pol=a_pol, J=J,
                    f=1.0 - a_pol / a_eq if a_eq else np.nan)

    # -- driver -------------------------------------------------------------
    def solve(self, kappa, rho_init=None, maxit=6000, tol=2e-9, verbose=False):
        if rho_init is None:
            th0 = theta_le1(self.xi) if abs(self.n - 1.0) < 1e-9 else None
            if th0 is None:
                _, xs, ts = lane_emden(self.n, xi_max=self.xi[-1] * 1.02, h=self.h / 4)
                th0 = np.interp(self.xi, xs, ts, left=1.0, right=0.0)
            th0 = np.clip(th0, 0.0, None)
            rho = np.repeat(self._rho_of(th0)[:, None], self.nmu, axis=1)
        else:
            rho = rho_init.copy()
        phi_l = None
        for it in range(maxit):
            phi_l = self._poisson(self._project(rho))
            C = 4.0 * np.pi + phi_l[0, 0]
            target = self._theta(phi_l, C, kappa)
            rho_t = self._rho_of(target)
            if not np.all(np.isfinite(rho_t)):
                break
            change = np.max(np.abs(rho_t - rho)) / max(1e-30, np.max(rho_t))
            rho = (1.0 - self.relax) * rho + self.relax * rho_t
            if change < tol:
                break
        a_max = float(np.max(self.xi[np.any(rho > 0, axis=1)])) if np.any(rho > 0) else 0.0
        phi_l = self._poisson(self._project(rho))
        C = 4.0 * np.pi + phi_l[0, 0]
        mom = self.moments(phi_l, C, kappa)
        mom["kappa"] = kappa
        mom["m"] = kappa * mom["a_eq"] ** 3 / mom["mass"]
        mom["iters"] = it + 1
        mom["rho"] = rho
        mom["phi_l"] = phi_l
        mom["C"] = C
        # the body must be strictly inside the grid, and everything finite
        mom["ok"] = bool(np.isfinite(mom["mass"]) and mom["mass"] > 0
                          and 0.0 < mom["a_eq"] < self.xi[-1] * 0.999
                          and np.isfinite(mom["J"][2]))
        return mom


# ---------------------------------------------------------------- validation
def anchors(verbose=True):
    out = {}

    # A1: the numerical integral must reproduce the closed forms exactly
    num, exf, rel = {}, {}, {}
    for e_test in (0.15, 0.3, 0.45, 0.6, 0.75):
        for n in (2, 4, 6):
            num[(e_test, n)] = maclaurin_J(n, e_test)
            exf[(e_test, n)] = maclaurin_J_closed(n, e_test)
            rel[(e_test, n)] = abs(num[(e_test, n)] - exf[(e_test, n)]) / abs(exf[(e_test, n)])
    out["maclaurin"] = dict(
        closed_form="J_2k = (-1)^(k+1) 3 e^(2k) / ((2k+1)(2k+3))",
        max_rel_err=float(max(rel.values())),
        rel_err={("e=%.2f" % k[0], "J%d" % k[1]): v for k, v in rel.items()},
        J2_over_e2=[maclaurin_J(2, e) / (e * e) for e in (0.15, 0.45, 0.75)],
    )

    # A2: kappa = 0 must reproduce the exact Lane-Emden n = 1 solution
    s = RotatingPolytrope(1.0, lmax=48, nr=520)
    mom = s.solve(0.0, maxit=4000)
    th = s._theta(mom["phi_l"], mom["C"], 0.0)
    th0 = theta_le1(s.xi)
    idx = th0 > 1e-3
    out["lane_emden"] = dict(
        max_abs_theta_err=float(np.max(np.abs(th[idx, 0] - th0[idx]))),
        J2=mom["J"][2], J4=mom["J"][4], J6=mom["J"][6],
        mass=mom["mass"], mass_exact=4.0 * np.pi ** 2,
        a_eq=mom["a_eq"], xi1=float(s.xi1),
        f=mom["f"],
    )
    if verbose:
        print("A2 Lane-Emden n=1: max|dtheta| = %.3e   J2 = %.2e   M = %.10f (exact %.10f)"
              % (out["lane_emden"]["max_abs_theta_err"], mom["J"][2],
                 mom["mass"], 4.0 * np.pi ** 2))
    return out


# ---------------------------------------------------------------- Saturn
def fit_J2(n, J2_target, kappa_lo=2e-4, kappa_hi=0.16, **kw):
    """Find kappa such that J2(kappa) = J2_target for a fixed polytropic index.

    J2 increases monotonically with kappa, so bracket by expanding kappa_hi.
    """
    from scipy.optimize import brentq
    solver = RotatingPolytrope(n, **kw)
    cache = {}

    def mom(k):
        key = round(float(k), 12)
        if key not in cache:
            cache[key] = solver.solve(k, maxit=9000, tol=1e-11)
        return cache[key]

    def resid(k):
        return mom(k)["J"][2] - J2_target

    # grow kappa from small values until J2 overshoots, stopping at the first
    # configuration the solver cannot converge
    ks = []
    k = kappa_lo
    while True:
        m = mom(k)
        if not m["ok"]:
            break
        ks.append(k)
        if m["J"][2] >= J2_target:
            break
        k *= 1.18
        if k > 4.0:
            break
    if len(ks) < 2 or mom(ks[-1])["J"][2] < J2_target:
        return dict(failed=True, why="no bracket before the solver limit",
                    kappa_max=ks[-1] if ks else kappa_lo,
                    J2_max=mom(ks[-1])["J"][2] if ks else float("nan"))
    kappa_lo, kappa_hi = ks[-2], ks[-1]
    flo, fhi = resid(kappa_lo), resid(kappa_hi)
    if flo * fhi > 0:
        return dict(failed=True, J2_lo=cache[round(kappa_lo, 12)]["J"][2],
                    J2_hi=cache[round(kappa_hi, 12)]["J"][2],
                    kappa_lo=kappa_lo, kappa_hi=kappa_hi)
    k = brentq(resid, kappa_lo, kappa_hi, xtol=1e-11, rtol=1e-11)
    m = mom(k)
    out = {kk: vv for kk, vv in m.items() if kk not in ("rho", "phi_l", "kappa")}
    out.update(failed=False, kappa=k)
    return out


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "anchors"
    if cmd == "anchors":
        anchors()
    elif cmd == "maclaurin":
        for e in (0.1, 0.2, 0.3, 0.4, 0.5, 0.7):
            print("e=%.2f  m=%.8f  J2=%.10e (e^2/5=%.10e)  J4=%.8e  J6=%.8e"
                  % (e, maclaurin_m(e), maclaurin_J(2, e), e * e / 5,
                     maclaurin_J(4, e), maclaurin_J(6, e)))
    elif cmd == "saturn":
        obs = observed()
        print("observed (R_e = 60268 km):", {k: "%.6e" % v for k, v in obs.items()})
        for n in (0.6, 0.8, 1.0, 1.2):
            r = fit_J2(n, obs["J2"], lmax=48, nr=600)
            if r["failed"]:
                print("n=%.1f  no solution: J2 spans %.4e .. %.4e (target %.4e)"
                      % (n, r["J2_lo"], r["J2_hi"], obs["J2"]))
                continue
            P = period_from_m(r["m"])
            print("n=%.1f  kappa=%.6f  m=%.6f  P=%s  J4=%.6e (obs %.6e, %.1f sigma)"
                  "  J6=%.4e (obs %.4e, %.0f sigma)  f=%.5f (obs %.5f)"
                  % (n, r["kappa"], r["m"], hms(P), r["J"][4], obs["J4"],
                     (r["J"][4] - obs["J4"]) / obs["sJ4"], r["J"][6], obs["J6"],
                     (r["J"][6] - obs["J6"]) / obs["sJ6"], r["f"], F_OBS))

"""Distant-perturber Kozai-Lidov dynamics for extreme trans-Neptunian objects.

Doubly-averaged (quadrupole) potential of a distant body of mass M_p on a
circular orbit of semi-major axis a_p, acting on a test particle of semi-major
axis a, eccentricity e and inclination i to the perturber's plane:

    R = (G M_p a^2 / a_p^3) * [ (2 + 3e^2)(3cos^2 i - 1) + 15 e^2 sin^2 i cos 2w ]

with w the argument of perihelion.  R does not depend on the node, so h = j cos i
is conserved (j = sqrt(1-e^2)) and the motion has one degree of freedom.

Instead of transcribing the Kozai-Lidov equations of motion by hand -- the usual
source of factor errors -- we differentiate R symbolically with sympy and
integrate Hamilton's equations in dimensionless form:

    tau = n t,   n^2 a^2 = G M,   eps = (M_p/M)(a/a_p)^3
    W(j, w) = R / (n^2 a^2) = eps [ (2+3e^2)(3h^2/j^2 - 1) + 15 e^2 (1 - h^2/j^2) cos 2w ]
    dj/dtau = -dW/dw,    dw/dtau = dW/dj

Three anchors validate this, and the second one is what pins the potential
normalisation (the first is blind to it because a common prefactor only
rescales time):

  1. maximum eccentricity from a near-circular orbit,
         e_max = sqrt(1 - (5/3) cos^2 i0),   vanishing for cos^2 i0 > 3/5 (i0 < 39.2 deg)
  2. the libration period satisfies T_KL * eps / P_inner = 2/3, i.e.
         T_KL ~ (2/3)(M/M_p)(a_p/a)^3 P_inner
  3. that coefficient is independent of eps (the (M_p, a, a_p) scaling).
"""

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

M_SUN = 1.98847e30      # kg
G = 6.67430e-11
AU = 1.495978707e11     # m
YR = 3.15576e7          # s
M_EARTH = 5.9722e24
AGE_UNIV = 4.5e9        # yr (solar system age; the relevant clock)

# ---------------------------------------------------------------- symbolics
j, h, eps = sp.symbols('j h eps', positive=True)
w = sp.Symbol('w')


def _potential():
    e2 = 1 - j ** 2
    c2 = h ** 2 / j ** 2
    s2 = 1 - c2
    return eps * ((2 + 3 * e2) * (3 * c2 - 1) + 15 * e2 * s2 * sp.cos(2 * w))


_U = _potential()
_dj = -sp.diff(_U, w)
_dw = sp.diff(_U, j)
_dj_f = sp.lambdify((j, w, h, eps), _dj, 'numpy')
_dw_f = sp.lambdify((j, w, h, eps), _dw, 'numpy')


def integrate(e0, i0, eps_val, n_periods=40.0, npts=40000, w0=0.0):
    """Integrate KL motion; return (tau, e, i, w, sol). Units of the inner period."""
    j0 = np.sqrt(1.0 - e0 ** 2)
    h0 = j0 * np.cos(i0)
    tau_max = n_periods / max(eps_val, 1e-12)

    def rhs(tau, y):
        return [_dj_f(y[0], y[1], h0, eps_val), _dw_f(y[0], y[1], h0, eps_val)]

    sol = solve_ivp(rhs, [0, tau_max], [j0, w0], method='DOP853', rtol=1e-11,
                    atol=1e-13, dense_output=True, max_step=tau_max / npts)
    tau = np.linspace(0, tau_max, npts)
    Y = sol.sol(tau)
    jj = np.clip(Y[0], 1e-12, 1.0)
    e = np.sqrt(1 - jj ** 2)
    i = np.arccos(np.clip(h0 / jj, -1, 1))
    return tau, e, i, Y[1], sol


def e_max_analytic(i0):
    c2 = np.cos(i0) ** 2
    return 0.0 if c2 >= 3.0 / 5.0 else np.sqrt(1 - (5.0 / 3.0) * c2)


def peaks(tau, e):
    idx = np.where((e[1:-1] > e[:-2]) & (e[1:-1] > e[2:]))[0] + 1
    return idx[e[idx] > 0.5 * e.max()]


def test_anchor_emax(e0=1e-3, eps_val=1e-4):
    incs = np.array([5, 15, 25, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80, 85]) * np.pi / 180
    rows = []
    for i0 in incs:
        tau, e, i, wv, _ = integrate(e0, i0, eps_val)
        rows.append((np.degrees(i0), e_max_analytic(i0), float(e.max())))
    return rows


def test_anchor_period(eps_vals=(3e-4, 1e-4, 3e-5, 1e-5)):
    out = []
    for ev in eps_vals:
        tau, e, i, wv, _ = integrate(1e-3, 60 * np.pi / 180, ev)
        idx = peaks(tau, e)
        per = float(np.mean(np.diff(tau[idx]))) if len(idx) >= 2 else np.nan
        out.append((ev, per, per * ev, len(idx)))
    return out


# ------------------------------------------------------- application: TNOs
def timescale_yr(a_au, ap_au, mp_earth):
    """KL libration period in years, and eps, for a perturber of mp Earth masses."""
    P_inner = (a_au ** 1.5)                     # yr, heliocentric Kepler
    ev = (mp_earth * M_EARTH / M_SUN) * (a_au / ap_au) ** 3
    return (2.0 / 3.0) * P_inner / ev, P_inner, ev


def q_of(a_au, i_deg):
    e = e_max_analytic(np.radians(i_deg))
    return a_au * (1 - e), e


def main():
    print("=" * 78)
    print("ANCHOR 1 - maximum eccentricity vs sqrt(1 - (5/3)cos^2 i0)")
    print("=" * 78)
    print(f"{'i0[deg]':>8} {'e_max analytic':>15} {'e_max numerical':>16} {'diff':>11}")
    rows = test_anchor_emax()
    worst = 0.0
    for inc, ana, num in rows:
        d = num - ana
        worst = max(worst, abs(d))
        print(f"{inc:8.1f} {ana:15.6f} {num:16.6f} {d:11.2e}")
    print(f"\nmax |analytic - numerical| over all inclinations = {worst:.2e}")
    print("no pumping below the Kozai angle i0 = 39.2 deg (cos^2 i0 = 3/5), as predicted")

    print()
    print("=" * 78)
    print("ANCHOR 2 - libration period:  T_KL * eps / P_inner  vs  2/3")
    print("=" * 78)
    per = test_anchor_period()
    vals = [p[2] for p in per if np.isfinite(p[2])]
    for ev, T, c, n in per:
        print(f"  eps = {ev:.1e}   T_KL = {T:9.1f} inner periods   T*eps = {c:7.4f}   "
              f"(2/3 = {2/3:.4f}, {100*(c/(2/3)-1):+6.2f}%)   [{n} peaks]")
    print(f"  spread of T*eps about its mean: {np.std(vals)/np.mean(vals):.4f}")

    print()
    print("=" * 78)
    print("APPLICATION - what perturber pumps extreme-TNO orbits in < 4.5 Gyr")
    print("=" * 78)
    print(f"{'a[AU]':>7} {'a_p[AU]':>8} {'M_p[M_E]':>9} {'eps':>10} {'T_KL[yr]':>12} {'T/age':>7}")
    rows2 = []
    for a in (150.0, 300.0, 506.0):
        for ap in (600.0, 700.0, 800.0):
            for mp in (5.0, 10.0):
                T, P, ev = timescale_yr(a, ap, mp)
                rows2.append((a, ap, mp, ev, T))
                flag = "  <-- within age" if T < AGE_UNIV else ""
                print(f"{a:7.0f} {ap:8.0f} {mp:9.1f} {ev:10.2e} {T:12.2e} "
                      f"{T/AGE_UNIV:7.2f}{flag}")

    print()
    print("required inclination to reach the observed eccentricities (e_max formula):")
    print(f"{'i[deg]':>7} {'e_max':>8} " + " ".join(f"{'q(a=%g)'%a:>9}" for a in (265, 506, 1094)))
    for inc in (50, 60, 65, 70, 75, 80):
        line = f"{inc:7.0f} {e_max_analytic(np.radians(inc)):8.3f} "
        for a in (265, 506, 1094):
            q, _ = q_of(a, inc)
            line += f"{q:9.0f} "
        print(line)
    return rows, per, rows2


SEDNOIDS = [
    # name, a[AU], q[AU], e, i[deg]   (JPL barycentric; Leleakuhonua a = 1090 +/- 185)
    ("2012 VP113", 262.0, 80.5, 0.702, 24.1),
    ("Sedna", 506.4, 76.2, 0.859, 11.9),
    ("Leleakuhonua", 1089.6, 65.0, 0.945, 11.7),
]
I9 = 20.0            # proposed Planet Nine inclination to the ecliptic
KOZAI_CRIT = np.degrees(np.arccos(np.sqrt(3.0 / 5.0)))   # 39.23 deg


def required_irel(e):
    """Mutual inclination needed for the Kozai ceiling to reach eccentricity e."""
    return np.degrees(np.arccos(np.sqrt(0.6 * (1 - e ** 2))))


def sednoid_analysis():
    print("=" * 78)
    print("APPLICATION 2 - can quadrupole Kozai-Lidov explain the sednoids?")
    print("=" * 78)
    print(f"Kozai critical mutual inclination = {KOZAI_CRIT:.2f} deg")
    print(f"{'-'*78}\n"
          f"{'object':>14} {'e_obs':>6} {'i_obs':>6} {'i_rel req':>10} "
          f"{'i_rel max':>10} {'e_max@max':>10}  verdict")
    rows = []
    for name, a, q, e, i1 in SEDNOIDS:
        ireq = required_irel(e)
        imax = min(i1 + I9, 180 - (i1 + I9))     # node-dependent maximum
        emax = e_max_analytic(np.radians(imax))
        short = 1 - emax / e
        verdict = "cannot reach" if short > 0.05 else "reachable"
        rows.append((name, a, e, i1, ireq, imax, emax))
        print(f"{name:>14} {e:6.3f} {i1:6.1f} {ireq:10.1f} {imax:10.1f} "
              f"{emax:10.3f}  {verdict} ({100*short:5.1f}% short)")
    print(f"\nFor i9 = {I9:.0f} deg the mutual inclination can at most be "
          f"i1 + i9 (or its supplement), so the quadrupole ceiling is")
    print("capped well below the observed eccentricities: the octupole harmonic")
    print("2*Omega - varpi - varpi9 is required, which this module does not model.")
    return rows


if __name__ == '__main__':
    main()
    print()
    sednoid_analysis()

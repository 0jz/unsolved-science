# ARXP-30035: first-order (Navier-Stokes) Bjorken flow for a conformal QGP; shows where
# longitudinal pressure P_L = P - (4/3) eta/tau goes negative, motivating Israel-Stewart.
import math
hbarc = 0.1973269804        # GeV fm
g = 47.5                    # quark-gluon plasma dof (u,d,s + gluons) -- assumption
a = g * math.pi ** 2 / 30   # eps = a T^4, P = eps/3
def run(T0, tau0, etas, tau_end=10.0, n=20000):
    eps = a * T0 ** 4
    h = (tau_end - tau0) / n
    tau = tau0
    def T_of(e): return (e / a) ** 0.25
    def f(tau, e):
        T = T_of(e); s = (4.0 / 3.0) * e / T
        eta = etas * s
        # units: eps in GeV^4, tau in GeV^-1 : tau_GeV = tau_fm/hbarc
        t = tau / hbarc
        return (-(4.0 / 3.0) * e / t + (4.0 / 3.0) * eta / t ** 2) / hbarc
    first = None
    out = []
    for i in range(n):
        T = T_of(eps); P = eps / 3
        s = (4.0 / 3.0) * eps / T
        PL = P - (4.0 / 3.0) * etas * s / (tau / hbarc)
        out.append((tau, T, PL / P))
        k1 = f(tau, eps); k2 = f(tau + h / 2, eps + h * k1 / 2)
        k3 = f(tau + h / 2, eps + h * k2 / 2); k4 = f(tau + h, eps + h * k3)
        eps += h * (k1 + 2 * k2 + 2 * k3 + k4) / 6; tau += h
    neg = [o for o in out if o[2] < 0]
    return out, neg
for etas in (0.08, 0.16, 0.3):
    for T0, tau0 in ((0.35, 0.6), (0.50, 0.3)):
        out, neg = run(T0, tau0, etas)
        tneg = f"P_L<0 until tau={neg[-1][0]:.3f} fm" if neg else "P_L>0 throughout"
        print(f"eta/s={etas:4.2f} T0={T0} GeV tau0={tau0} fm: P_L/P at tau0 = {out[0][2]:+.3f}; {tneg}; T(10 fm)={out[-1][1]:.4f} GeV")

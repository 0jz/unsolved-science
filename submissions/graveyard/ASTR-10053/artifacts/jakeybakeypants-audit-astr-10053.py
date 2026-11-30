# ASTR-10053: gravitational-wave-only inspiral time of a supermassive BH binary (Peters 1964
# equations, integrated numerically) starting at a = 1 pc. Shows GW emission alone cannot
# close the final parsec; says nothing about which environmental mechanism does.
import math
G = 6.674e-11; c = 2.998e8; Msun = 1.989e30; pc = 3.0857e16; yr = 3.156e7
def tgw_circ(a, m1, m2):
    return (5 / 256) * c ** 5 * a ** 4 / (G ** 3 * m1 * m2 * (m1 + m2))
def tgw_ecc(a0, e0, m1, m2, n=20000):
    # integrate dt = da / (da/dt) along the (a,e) track using e as the variable
    # Peters: da/de = 12/19 * a/e * (1+73/24 e^2+37/96 e^4)/((1-e^2)(1+121/304 e^2))
    if e0 < 1e-6: return tgw_circ(a0, m1, m2)
    k = (64 / 5) * G ** 3 * m1 * m2 * (m1 + m2) / c ** 5
    def adot(a, e):
        return -k / (a ** 3 * (1 - e * e) ** 3.5) * (1 + 73 / 24 * e * e + 37 / 96 * e ** 4)
    def dade(a, e):
        return (12 / 19) * a / e * (1 + 73 / 24 * e * e + 37 / 96 * e ** 4) / ((1 - e * e) * (1 + 121 / 304 * e * e))
    # integrate over e from e0 to ~0 with RK4 on a(e); t = integral da/adot
    a, e = a0, e0; t = 0.0
    h = -e0 / n
    def f(e, a): return dade(a, e)
    for _ in range(n - 1):
        k1 = f(e, a); k2 = f(e + h / 2, a + h * k1 / 2); k3 = f(e + h / 2, a + h * k2 / 2); k4 = f(e + h, a + h * k3)
        anew = a + h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
        t += -(anew - a) / (0.5 * (-adot(a, e) - adot(anew, e + h)))
        a, e = anew, e + h
    return t + tgw_circ(a, m1, m2)
H0 = 13.8e9 * yr
for m in (1e8, 1e9):
    M = m * Msun
    print(f"m1=m2={m:.0e} Msun, a=1 pc:")
    for e in (0.0, 0.5, 0.9, 0.99):
        t = tgw_ecc(pc, e, M, M)
        print(f"  e0={e:4.2f}  t_GW = {t/yr:.3e} yr  = {t/H0:.3e} Hubble times")
    # separation at which circular t_GW equals Hubble time
    a_h = (H0 * G ** 3 * M * M * 2 * M * 256 / (5 * c ** 5)) ** 0.25
    print(f"  circular a(t_GW = 13.8 Gyr) = {a_h/pc:.4f} pc")

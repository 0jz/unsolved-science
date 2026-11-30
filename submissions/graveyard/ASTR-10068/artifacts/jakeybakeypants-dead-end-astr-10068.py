"""ASTR-10068 dead end: is the cosmic coincidence explained by a naive timing-window measure?

Flat LCDM, Omega_m0 = 0.315, Omega_L0 = 0.685 (Planck-like). The ratio of
dark-energy to matter density is r(a) = (Omega_L0/Omega_m0) * a^3.
We measure how much of cosmic history (in several time variables) has
r within a factor of 10 or 3 of unity. Stdlib only.
"""
import math

OM, OL = 0.315, 0.685
r = lambda a: (OL / OM) * a ** 3
H = lambda a: math.sqrt(OM * a ** -3 + OL)  # in units of H0

# ln a window where 1/k <= r <= k
for k in (10, 3):
    lo = (1 / k * OM / OL) ** (1 / 3)
    hi = (k * OM / OL) ** (1 / 3)
    print(f"k={k}: a in [{lo:.4f}, {hi:.4f}], delta ln a = {math.log(hi/lo):.4f}"
          f" (= ln(k^2)/3 = {math.log(k*k)/3:.4f})")

# cosmic time t(a) = int da / (a H)  (units 1/H0), numeric Simpson
def t_of(a, n=200000):
    a0 = 1e-8
    h = (a - a0) / n
    f = lambda x: 1 / (x * H(x))
    s = f(a0) + f(a)
    for i in range(1, n):
        s += f(a0 + i * h) * (4 if i % 2 else 2)
    return s * h / 3

t0 = t_of(1.0)
print(f"t0 = {t0:.4f}/H0 (= {t0*977.8/67.4*1e0/1:.2f} Gyr for H0=67.4 scaled 977.8/H0)")
# analytic check: t = 2/(3 sqrt(OL)) asinh(sqrt(OL/OM) a^1.5)
ta = 2 / (3 * math.sqrt(OL)) * math.asinh(math.sqrt(OL / OM) * 1.0 ** 1.5)
print(f"analytic t0 = {ta:.4f}/H0")

# fraction of ln a between matter-radiation equality (a~3e-4) and a=1e3 within window
aeq = 3e-4
for k in (10, 3):
    lo = (1 / k * OM / OL) ** (1 / 3); hi = (k * OM / OL) ** (1 / 3)
    span = math.log(1e3 / aeq)
    print(f"k={k}: fraction of ln a in [a_eq, 1e3] = {math.log(hi/lo)/span:.4f}")
    tl, th = t_of(lo, 20000), t_of(hi, 20000)
    print(f"k={k}: window in t: {tl:.4f}..{th:.4f}/H0; present is {t0:.4f}")

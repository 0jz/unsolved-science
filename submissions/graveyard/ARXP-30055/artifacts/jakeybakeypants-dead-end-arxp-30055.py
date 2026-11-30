"""ARXP-30055 dead end: Chevy one-particle-hole ansatz for the equal-mass Fermi polaron
at unitarity (1/kF a = 0), units hbar=m=kF=1. Stdlib only.

E = int_{q<1} d3q/(2pi)^3 Gamma(q,E), Gamma = 1/Gamma^-1 (T-matrix),
Gamma^-1(q,E) = int d3k/(2pi)^3 [ theta(k>1)/(k^2 - q k x - E) |_angavg - 1/k^2 ]
Angular average: (1/(2B)) ln((A+B)/(A-B)), A=k^2-E, B=q k.
Known literature value: -0.6066 E_F (Chevy 2006; Combescot et al 2007).
"""
import math


def simpson(f, a, b, n):
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += f(a + i * h) * (4 if i % 2 else 2)
    return s * h / 3


def L(k, q, E):
    A, B = k * k - E, q * k
    if B < 1e-12:
        return 1 / A
    return math.log((A + B) / (A - B)) / (2 * B)


def ginv(q, E, n=400):
    # int_1^inf k^2 L dk - 1/k^2*k^2 ... = int_1^inf (k^2 L - 1) dk - int_0^1 dk
    def g(s):
        if s == 0:
            return 0.0  # (k^2 L - 1)/s^-2 -> E-dependent finite; integrand s^2*(k^2L-1)/s^2
        k = 1 / s
        return (k * k * L(k, q, E) - 1) / (s * s)
    # near s=0, (k^2 L -1) ~ (E + q^2/3 ... )/k^2 -> g -> finite; use tiny s for endpoint
    def gg(s):
        return g(max(s, 1e-6))
    return (simpson(gg, 0.0, 1.0, n) - 1.0) / (2 * math.pi ** 2)


def F(E, nq=200):
    val = simpson(lambda q: q * q / ginv(q, E), 0.0, 1.0, nq) / (2 * math.pi ** 2)
    return val - E


lo, hi = -1.5, -0.05
for _ in range(50):
    mid = (lo + hi) / 2
    if F(lo) * F(mid) <= 0:
        hi = mid
    else:
        lo = mid
E = (lo + hi) / 2
print(f"F(-1.5)={F(-1.5):.5f} F(-0.05)={F(-0.05):.5f}")
print(f"Chevy 1p1h polaron energy at unitarity: E = {E:.4f} E_F (literature -0.6066)")

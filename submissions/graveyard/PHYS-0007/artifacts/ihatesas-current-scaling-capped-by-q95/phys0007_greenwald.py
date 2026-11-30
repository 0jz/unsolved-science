#!/usr/bin/env python3
"""PHYS-0007: raising I_p to raise the Greenwald limit is capped algebraically
by the external-kink safety-factor limit q_95 >= 2.

Definitions (n_G in 1e20 m^-3, I_p in MA, a and R in m, B_t in T):
    n_G  = I_p / (pi a^2)
    q_95 ~ C * a^2 B_t / (R I_p) * f_shape ,   C = 2*pi/mu_0 = 5.0 (SI),
                                               f_shape ~ 2.6 for a D-shaped plasma
Eliminating I_p:
    n_G = (C f_shape / pi) * B_t / (R q_95) = 0.796 * f_shape * B_t / (R q_95)

With q_95 >= 2 (external kink) the Greenwald limit is bounded by
    n_G <= 0.398 * f_shape * B_t / R ,
independent of I_p. So an I_p campaign buys at most the 1/q_95 factor and
saturates: the density limit at fixed B_t and R is a safety-factor statement.
"""
import math

C = 2 * math.pi / (4e-7 * math.pi) * 1e-6  # 2*pi/mu_0, with I_p in MA -> 5.0

cases = [
    ("ITER", 2.0, 6.2, 5.3, 15.0, 2.6),
    ("DIII-D", 0.67, 1.67, 2.1, 1.5, 2.4),
    ("JET", 0.90, 2.96, 3.4, 4.0, 2.5),
    ("SPARC", 0.57, 1.85, 12.2, 8.7, 2.6),
]
print(f"{'device':>8} {'a':>5} {'R':>5} {'B_t':>5} {'I_p':>6} {'n_G':>8} {'q_95':>6} {'n_G at q_95=2':>14}")
for name, a, R, Bt, Ip, fshape in cases:
    nG = Ip / (math.pi * a**2)
    q95 = C * fshape * a**2 * Bt / (R * Ip)
    cap = 0.796 * fshape * Bt / R
    print(f"{name:>8} {a:5.2f} {R:5.2f} {Bt:5.1f} {Ip:6.1f} {nG:8.2f} {q95:6.2f} {cap:14.2f}")

print()
print("q_95 at the kink limit (2.0) caps n_G at 0.796*f_shape*B_t/R:")
for Bt, R, fshape in ((5.3, 6.2, 2.6), (12.2, 1.85, 2.6), (2.1, 1.67, 2.4)):
    print(f"  B_t={Bt:5.1f} T, R={R:4.2f} m -> n_G <= {0.796*fshape*Bt/R:5.2f} e20 m^-3")

print()
print("Ratio bought by a pure I_p campaign at fixed geometry, q_95 = 2 -> 4:")
print(f"  n_G(4)/n_G(2) = {(2/4):.2f};  below q_95 = 2 the kink mode grows.")
print()
print("Therefore a 'first-principles theory that surpasses n_G' cannot be")
print("delivered by raising I_p: at fixed B_t, R the achievable density limit")
print("is q_95-bounded and saturates at 0.8 f B_t/R. Any margin above that")
print("requires B_t, R, or a non-Greenwald transport mechanism (impurity")
print("radiation, SOL detachment, external RMP), not current.")

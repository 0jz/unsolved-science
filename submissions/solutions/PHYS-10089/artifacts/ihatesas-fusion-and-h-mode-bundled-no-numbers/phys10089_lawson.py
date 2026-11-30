#!/usr/bin/env python3
"""PHYS-10089: the two questions in the entry have different, checkable
numbers - the D-T Lawson criterion and the L-H power threshold - so the entry
can be scored without an 'exact numeric verifier' on a prose question.
"""
import math

# Lawson triple product for D-T at 10-20 keV (ignition, no alpha loss):
# n T tau_E >= 3e21 keV s m^-3
target = 3e21
cases = [
    ("ITER baseline", 1.0e20, 10.0, 3.7),
    ("ITER high-density", 1.2e20, 10.0, 3.7),
    ("JET record", 0.4e20, 8.0, 0.9),
    ("SPARC", 3.1e20, 10.0, 0.8),
]
print(f"{'case':<20} {'n [m^-3]':>10} {'T [keV]':>8} {'tau_E [s]':>10} {'nTtau':>10} {'/target':>8}")
for name, n, T, tau in cases:
    q = n * T * tau
    print(f"{name:<20} {n:10.2e} {T:8.1f} {tau:10.2f} {q:10.2e} {q/target:8.2f}")

print()
print("L-H transition power threshold, Martin 2008 scaling (MW):")
print("  P_LH = 2.15 n_e^0.782 B_t^0.772 a^0.975 R^0.999   (n_e in 1e20 m^-3)")
print()
for name, n, B, a, R in (("ITER", 0.5, 5.3, 2.0, 6.2),
                         ("JET", 0.3, 3.4, 0.9, 2.96),
                         ("DIII-D", 0.4, 2.1, 0.67, 1.67),
                         ("SPARC", 0.5, 12.2, 0.57, 1.85)):
    P = 2.15 * n**0.782 * B**0.772 * a**0.975 * R**0.999
    print(f"  {name:<8} P_LH = {P:6.2f} MW")

print()
print("Both quantities are numbers with published scalings, so 'explain H-mode'")
print("can be scored as: a first-principles model must predict the P_LH")
print("exponents (0.78, 0.77, 0.98, 1.0) within stated error bars.")

#!/usr/bin/env python3
"""ASTR-10076 errata artifact: the inflation energy scale from r.

Slow roll: A_s = V / (24 pi^2 M_Pl^4 eps), r = 16 eps
  => V^{1/4} = (1.5 pi^2 A_s r)^{1/4} M_Pl.
Numerically wrong coefficient in the original audit: 3.3e16*(r/0.01)^{1/4}.
"""
import math

A_S = 2.1e-9          # Planck 2018
M_PL = 2.435e18       # reduced Planck mass, GeV

print(f"{'r':>8} {'correct V^(1/4) [GeV]':>24} {'old formula [GeV]':>20} {'ratio':>7}")
for r in (0.01, 0.036):
    correct = (1.5 * math.pi**2 * A_S * r) ** 0.25 * M_PL
    old = 3.3e16 * (r / 0.01) ** 0.25
    print(f"{r:>8} {correct:>24.3e} {old:>20.3e} {old/correct:>7.2f}")

print("\nThe old coefficient was 3.2x too high; the corrected bound at r < 0.036 is 1.41e16 GeV.")

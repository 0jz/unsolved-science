#!/usr/bin/env python3
"""PHYS-10016: 'is there any relation between the two energy densities' has no
threshold as written. The coincidence can be stated as a statistic: the
redshift interval where rho_DE / rho_DM stays within a decade of unity.
"""
import math

Om = 0.315
Ob = 0.049
Om_DE = 0.6847
Om_DM = Om - Ob

r0 = Om_DE / Om_DM
print(f"Omega_DE = {Om_DE:.4f}, Omega_DM = {Om_DM:.4f}")
print(f"rho_DE / rho_DM today = {r0:.3f}  (log10 = {math.log10(r0):+.3f})")
print()

# rho_DE const, rho_DM ~ (1+z)^3  ->  r(z) = r0 / (1+z)^3
for f in (0.01, 0.1, 1.0, 10.0, 100.0):
    z = (r0 / f) ** (1 / 3) - 1
    print(f"rho_DE/rho_DM = {f:6g} at z = {z:6.3f}")

z_lo = 0.0
z_hi = (r0 / 0.1) ** (1 / 3) - 1
print()
print(f"'within a decade' window: 0 <= z <= {z_hi:.2f}  "
      f"(the last {math.log(1+z_hi):.2f} e-folds of expansion)")
z_rec = 1100.0
print(f"post-recombination e-folds: ln(1+z_rec) = {math.log(1+z_rec):.2f}")
print(f"fraction of post-recombination history in the window: "
      f"{math.log(1+z_hi)/math.log(1+z_rec)*100:.1f}%")
print()
print("A model of the coincidence has to predict the number r(z=0) = 2.58 and")
print("the width of that window; 'any relation?' cannot be graded without them.")

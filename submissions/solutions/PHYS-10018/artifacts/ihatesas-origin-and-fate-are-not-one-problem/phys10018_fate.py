#!/usr/bin/env python3
"""PHYS-10018: the 'future of the universe' half is a model-dependent number,
not a menu. For constant w < -1 the Big Rip time is

    t_rip = (2/3) |1+w|^-1 H0^-1 / sqrt(Omega_DE)

so each of the four fates corresponds to a measured point in parameter space.
"""
import math

Gyr = 3.156e16
H0 = 67.4 / 3.086e19            # s^-1
OmDE = 0.6847

print(f"H0^-1 = {1/H0/Gyr:.1f} Gyr, Omega_DE = {OmDE}")
print()
print(f"{'w':>6} {'t_rip [Gyr]':>12}   fate")
for w in (-1.001, -1.01, -1.03, -1.1, -1.5, -2.0):
    trip = (2 / 3) / abs(1 + w) / H0 / math.sqrt(OmDE)
    print(f"{w:6.3f} {trip/Gyr:12.1f}   Big Rip")

print()
print("w = -1 exactly: de Sitter, Big Freeze (no Rip at finite time).")
print("Big Crunch needs Omega_k < 0 and/or a turning point; Big Bounce needs a")
print("contracting phase, i.e. a model with H crossing zero.")
print()
print("Current constraint w0 = -1.03 +/- 0.03 puts a constant-w Rip at")
for w in (-1.03 - 0.03, -1.03, -1.03 + 0.03):
    if w < -1:
        trip = (2 / 3) / abs(1 + w) / H0 / math.sqrt(OmDE)
        print(f"  w = {w:+.2f}: t_rip = {trip/Gyr:.0f} Gyr")
print()
print("So 'which fate' is answered by measuring (w0, wa, Omega_k) and reading")
print("off a number; the entry should ask for that number, not for a label.")

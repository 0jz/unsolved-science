#!/usr/bin/env python3
"""PHYS-10104: 'quantum mind' can be scored only through decoherence numbers.
Environment-induced decoherence time for a mass m superposed over a distance
Delta x at temperature T (Joos-Zeh / Tegmark scaling):

    tau_d = hbar^2 / (m k_B T Delta x^2)
"""
import math

hbar = 1.055e-34
kB = 1.381e-23
T = 310.0
neural = 1e-3   # s, typical neural integration time

print(f"{'m [kg]':>10} {'dx [m]':>10} {'tau_d [s]':>12} {'tau_d / 1 ms':>14}")
for m in (1e-22, 1e-21, 1e-19):
    for dx in (1e-9, 1e-8, 1e-7):
        tau = hbar**2 / (m * kB * T * dx**2)
        print(f"{m:10.0e} {dx:10.0e} {tau:12.2e} {tau/neural:14.2e}")

print()
print("For a protein-scale mass (1e-22 kg) displaced by 1 nm, tau_d ~ 1e-8 s;")
print("by 10 nm, ~1e-10 s. Both are 5-7 orders of magnitude shorter than the")
print("1 ms integration time of a neuron, so any superposed neural degree of")
print("freedom decoheres long before it can be used computationally.")
print()
print("Scaling: tau_d ~ 1/(m dx^2). To reach 1 ms at 310 K one needs")
for tau in (neural,):
    prod = hbar**2 / (kB * T * tau)
    print(f"  m*dx^2 <= {prod:.2e} kg m^2  (e.g. m = 1e-22 kg -> dx <= {math.sqrt(prod/1e-22):.2e} m)")
print()
print("That displacement is below atomic scale, so the 'warm brain' version of")
print("the hypothesis is bounded by decoherence, not by philosophy.")

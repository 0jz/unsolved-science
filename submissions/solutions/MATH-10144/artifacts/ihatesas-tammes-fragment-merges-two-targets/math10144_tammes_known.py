#!/usr/bin/env python3
"""MATH-10144: what the entry should state, computed.

Tammes: d(N) = max over N-point subsets of the unit sphere of the minimum
chordal distance. Solved for N = 3..14 and N = 24; open for N = 15..23 and
every N >= 25. Angular optima are published; chordal = 2 sin(theta/2).
"""
import math
known = {12: 63.4349488, 13: 57.1367031, 14: 55.6705700, 15: 53.6578501,
         16: 52.2443957, 17: 51.0903285}
print(f"{'N':>3} {'theta (deg)':>12} {'chordal':>9}  status")
for n, deg in known.items():
    chord = 2 * math.sin(math.radians(deg) / 2)
    print(f"{n:>3} {deg:>12.7f} {chord:>9.6f}  {'proved' if n <= 14 else 'best known, not proved'}")
ico = math.sqrt(2 - 2 / math.sqrt(5))
print(f"\nicosahedron check N=12: sqrt(2 - 2/sqrt(5)) = {ico:.6f} "
      f"(matches: {abs(ico - 2*math.sin(math.radians(known[12])/2)) < 1e-6})")
print("\nsolved: N = 3..14 and N = 24 (Robinson 1961).")
print("open: N = 15..23 (near-term exact) and N >= 25 (exact value finite,")
print("out of reach of exact methods; studied via asymptotically optimal codes).")
print("The entry gives no objective, no normalization and no target.")

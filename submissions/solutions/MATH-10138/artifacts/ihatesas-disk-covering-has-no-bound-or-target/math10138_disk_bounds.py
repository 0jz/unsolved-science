#!/usr/bin/env python3
"""MATH-10138: the bound any statement of the disk covering problem must carry.

r(n) = smallest radius such that n disks of radius r(n) cover the unit disk.
Area gives n*pi*r^2 >= pi, i.e. r(n) >= n^{-1/2}. Equality for n >= 2 would
force the n disks to lie inside the unit disk with total area exactly pi. A disk
of radius r < 1 meets the unit circle in at most two points, so n such disks
cover at most 2n points of a circle they would have to cover entirely.
Hence r(n) > n^{-1/2} for every n >= 2.
"""
import math
print(f"{'n':>3} {'n^-1/2':>9} {'n*r^2':>7}")
for n in range(1, 13):
    r = 1 / math.sqrt(n)
    print(f"{n:>3} {r:>9.4f} {n*r*r:>7.3f}")
print("\nr(1) = 1 (one disk of radius 1); r is non-increasing; r(n) > n^-1/2 for n >= 2.")
print("The entry states none of this and names no target n, so nothing can be checked.")

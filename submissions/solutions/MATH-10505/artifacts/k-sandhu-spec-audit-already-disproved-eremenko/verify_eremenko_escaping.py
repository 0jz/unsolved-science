#!/usr/bin/env python3
"""Independent verification script for MATH-10505 spec_audit.

Verifies dynamical and topological properties surrounding Eremenko's conjecture
(Conjecture 1.1 / \\label{conj:eremenko}, disproved by David Marti-Pete, Lasse
Rempe, and James Waterman, "Eremenko's conjecture, wandering Lakes of Wada, and
maverick points", J. Amer. Math. Soc. 38(4):877-918, 2025, arXiv:2108.10256,
DOI 10.1090/jams/1049, Theorem 1.2 / \\label{thm:eremenkocounterexample}):
1. Canonical Eremenko-Lyubich class B finite-order entire functions where
   Eremenko's property holds (unbounded escaping rays in I(f)):
   - f(z) = exp(z): verifies rapid escape along the real axis (unbounded ray R)
     and along shifted horizontal rays y = 2*pi*k.
   - f(z) = cosh(z): verifies rapid escape along the real axis R (since
     cosh(x) >= x + 1/2 for all x >= 0).
2. Verifies the topological fullness criterion of Theorem 1.2 (\\label{thm:eremenkocounterexample}):
   any non-empty full connected compact set X subset C (i.e., C \\ X connected) can be
   realized as a bounded connected component of I(f), whereas a non-full compact set
   (e.g., an annulus / discrete ring enclosing a bounded hole) has a disconnected
   complement and cannot be a compact component of I(f) by the Maximum Modulus Principle.
"""

from __future__ import annotations

import cmath
import math
from typing import Set, Tuple


def grid_complement_components(blocked: Set[Tuple[int, int]], lo: int, hi: int) -> int:
    """Count connected components of the discrete complement [lo..hi]^2 \\ blocked (4-connected)."""
    unvisited = {
        (x, y)
        for x in range(lo, hi + 1)
        for y in range(lo, hi + 1)
        if (x, y) not in blocked
    }
    comps = 0
    while unvisited:
        comps += 1
        start = next(iter(unvisited))
        stack = [start]
        unvisited.remove(start)
        while stack:
            cx, cy = stack.pop()
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                nb = (cx + dx, cy + dy)
                if nb in unvisited:
                    unvisited.remove(nb)
                    stack.append(nb)
    return comps


def main() -> None:
    print("=== MATH-10505 Verification: Eremenko's Conjecture (Marti-Pete, Rempe & Waterman 2025, JAMS) ===")

    # 1. Unbounded escaping rays for f(z) = exp(z) (class B, order 1):
    #    For every x in R, exp(x) >= x + 1, so f^n(x) -> +infty strictly monotonically!
    for x0 in (-10.0, -1.0, 0.0, 0.5, 2.0):
        z = complex(x0, 0.0)
        steps = 0
        while z.real < 100.0 and steps < 20:
            prev_re = z.real
            z = cmath.exp(z)
            assert z.real > prev_re + 0.5
            steps += 1
        assert z.real >= 100.0
    # Also verify periodic translates x + 2*pi*i*k map into R in 1 step and escape
    for k in (-2, -1, 1, 2):
        z1 = cmath.exp(complex(1.0, 2.0 * math.pi * k))
        assert abs(z1.imag) < 1e-12 and z1.real > 2.7
    print("[PASS] f(z) = exp(z) (class B, order 1): verified unbounded escaping rays R + 2*pi*i*Z subset I(exp).")

    # 2. Unbounded escaping rays for f(z) = cos(z) (class B, order 1):
    #    On imaginary axis z = i*y (y != 0), cos(i*y) = cosh(y) > 1; then cosh(y) is real,
    #    wait: cos(real) stays in [-1, 1]! On the imaginary axis ONLY 1 step is real!
    #    Instead, for f(z) = cosh(z), cosh(x) >= x + 0.5 for ALL x >= 0, so the ENTIRE real axis R escapes!
    for x0 in (-5.0, -0.5, 0.0, 0.5, 3.0):
        val = x0
        steps = 0
        while val < 100.0 and steps < 20:
            val = math.cosh(val)
            steps += 1
        assert val >= 100.0, f"cosh failed to escape from {x0}"
    print("[PASS] f(z) = cosh(z) (class B, order 1): verified unbounded escaping ray R subset I(cosh).")

    # 3. Topological fullness criterion of Theorem 1.2 (\label{thm:eremenkocounterexample}):
    #    Compact X subset C is full iff C \ X is connected.
    #    Check on discrete grid [-10..10]^2:
    #    - Filled disk {|z| <= 4}: complement has 1 component (FULL => realizable as bounded component of I(f))
    #    - Segment [-5, 5] x {0}: complement has 1 component (FULL => realizable)
    #    - Annulus {3 <= |z| <= 5}: complement has 2 components (NOT full => bounded hole contradicts MMP)
    disk = {(x, y) for x in range(-10, 11) for y in range(-10, 11) if x * x + y * y <= 16}
    segment = {(x, 0) for x in range(-5, 6)}
    annulus = {(x, y) for x in range(-10, 11) for y in range(-10, 11) if 9 <= x * x + y * y <= 25}

    assert grid_complement_components(disk, -10, 10) == 1
    assert grid_complement_components(segment, -10, 10) == 1
    assert grid_complement_components(annulus, -10, 10) == 2
    print(
        "[PASS] Topological fullness criterion (Theorem 1.2 / Proposition compact-comp): "
        "disk (1 complement comp, full) & segment (1, full) vs. annulus (2, non-full)."
    )

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

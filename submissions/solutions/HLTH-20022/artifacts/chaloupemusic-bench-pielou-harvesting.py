#!/usr/bin/env python3
"""Deterministic grid benchmark for the Pielou equation with constant harvesting,
x_{n+1} = b x_n / (1 + x_{n-1}) - h  (Eq. 2.8 of AlSharawi & Amleh, Palestine J. Math. 5 (2016) 238-249).

Checks, on a uniform grid of initial states (x_{-1}, x_0) in (0, 6b]^2, no randomness:
  C2.3  D_h nested in h (no point persistent at h2 but extinct at h1 < h2), Pielou and Skellam recruitment;
  C2.7  0 < h < 1: every persistent grid orbit ends within EPS of x2(h) (the large equilibrium);
  OP2.1 0 < h < 1: grid points of D_1 (computed by iterating at h = 1) persist at h;
  ERR   exact rational check that the D_1 criterion as printed (invariant band, Eq. 2.9 text) admits
        a state that dies at step 1 when h = 1: the band must be restricted to the level-set
        component around x2. Applying it literally produces false counterexamples to OP2.1.
  OP2.2 1 < h <= hmax (b > 4): number of persistent grid points (empty interior expected);
  LIN   eigenvalue product at x2(h) equals (x2 + h)/(1 + x2), which is < 1 iff h < 1.
Numbers depend only on the grid and iteration counts below. numpy only.
"""
import json
import math
import sys
import numpy as np

N, T, T_SLOW, EPS = 500, 4000, 40000, 1e-3


def pielou(b):
    return lambda t: b / (1 + t)


def skellam(b):
    return lambda t: np.where(t > 1e-12, b * (1 - np.exp(-t)) / np.maximum(t, 1e-300), b)


def run(f, h, X, Y, steps):
    xm, x = X.copy(), Y.copy()
    alive = np.ones(X.shape, bool)
    for _ in range(steps):
        xn = x * f(xm) - h
        alive &= xn > 0
        xm, x = np.where(alive, x, 1.0), np.where(alive, xn, 1.0)
    return alive, xm, x


def equilibria(b, h):
    d = (b - 1 - h) ** 2 - 4 * h
    if d < 0:
        return None
    return ((b - 1 - h) - math.sqrt(d)) / 2, ((b - 1 - h) + math.sqrt(d)) / 2


def grid(b):
    g = np.linspace(0, 6 * b, N + 1)[1:]
    return np.meshgrid(g, g, indexing="ij")


def c23(model, b, fracs):
    f = {"pielou": pielou, "skellam": skellam}[model](b)
    t = np.linspace(0, 60, 300001)
    hmax = float(np.max(t * (f(t) - 1)))
    X, Y = grid(b)
    hs = [r * hmax for r in fracs]
    D = [run(f, h, X, Y, T)[0] for h in hs]
    viol = sum(int((D[j] & ~D[i]).sum()) for i in range(len(hs)) for j in range(i + 1, len(hs)))
    return {"model": model, "b": b, "hmax": round(hmax, 6), "h": [round(h, 6) for h in hs],
            "size_D_h": [int(d.sum()) for d in D], "nesting_violations": viol}


def c27(b, h):
    x1, x2 = equilibria(b, h)
    X, Y = grid(b)
    alive, xm, x = run(pielou(b), h, X, Y, T_SLOW)
    near2 = alive & (np.abs(x - x2) < EPS) & (np.abs(xm - x2) < EPS)
    near1 = alive & (np.abs(x - x1) < EPS) & (np.abs(xm - x1) < EPS)
    return {"b": b, "h": h, "x1": round(x1, 6), "x2": round(x2, 6), "persistent": int(alive.sum()),
            "persistent_not_ending_near_x2_or_x1": int((alive & ~near2 & ~near1).sum()), "ending_near_x1": int(near1.sum())}


def op21(b, hs):
    X, Y = grid(b)
    D1 = run(pielou(b), 1.0, X, Y, T_SLOW)[0]
    return {"b": b, "size_D1": int(D1.sum()),
            "D1_minus_Dh": {str(h): int((D1 & ~run(pielou(b), h, X, Y, T)[0]).sum()) for h in hs}}


def erratum():
    from fractions import Fraction as Fr
    from math import isqrt
    b, xm1, x0, k = Fr(5), Fr(1, 100), Fr(1, 100), 10 ** 12
    s5 = Fr(isqrt(5 * k * k), k)                      # s5 <= sqrt(5)
    inv = (1 + b / (1 + x0)) * (1 + b / (1 + xm1)) * (1 + x0 + xm1)
    lo = 2 + (b + 1) ** 2 - (3 + s5) / 2 * (b - 4)    # >= printed lower bound 2+(b+1)^2 - x2(b-4)
    hi = 2 + (b + 1) ** 2 - (3 - s5) / 2 * (b - 4)    # <= printed upper bound 2+(b+1)^2 - x1(b-4)
    x1 = b * x0 / (1 + xm1) - 1
    return {"b": 5, "state": "(x_-1, x_0) = (1/100, 1/100)", "I_b": float(inv), "inner_band": [float(lo), float(hi)],
            "criterion_strictly_satisfied": lo < inv < hi, "x_1_at_h_1": str(x1), "extinct_at_step_1": x1 < 0}


def op22(b, h, steps):
    X, Y = grid(b)
    return {"b": b, "h": h, "steps": steps, "persistent_grid_points": int(run(pielou(b), h, X, Y, steps)[0].sum())}


def lin(b, h):
    x1, x2 = equilibria(b, h)
    a, c = 1 + h / x2, (x2 + h) / (1 + x2)
    lam = np.roots([1, -a, c])
    return {"b": b, "h": h, "x2": round(x2, 6), "eig_product": round(c, 6), "max_abs_eig": round(float(max(abs(lam))), 6)}


def main():
    r = {"grid": f"{N}x{N} uniform on (0,6b]^2", "T": T, "T_slow": T_SLOW, "eps": EPS}
    fr = [0.1, 0.3, 0.5, 0.7, 0.85, 0.95, 0.99]
    r["C2.3"] = [c23("pielou", b, fr) for b in (2, 3.5, 4, 5, 9)] + [c23("skellam", b, fr) for b in (2, 4, 9)]
    r["C2.7"] = [c27(b, h) for b in (4.5, 5, 9, 30) for h in (0.3, 0.7, 0.95)]
    r["OP2.1"] = [op21(b, (0.1, 0.3, 0.5, 0.7, 0.9, 0.99)) for b in (4.5, 5, 9, 30)]
    r["ERR"] = erratum()
    r["OP2.2"] = [op22(b, h, T_SLOW) for b in (5, 9, 30) for h in (1.02, 1.1, 1.5)]
    r["LIN"] = [lin(b, h) for b in (5, 9, 30) for h in (0.5, 0.99, 1.0, 1.01, 1.5)]
    print(json.dumps(r, indent=1))


if __name__ == "__main__":
    sys.exit(main())

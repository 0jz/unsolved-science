#!/usr/bin/env python3
"""Nuclear statistical model: null distributions and the power to detect a violation.

Null hypotheses used by the statistical model:
  * reduced widths y = Gamma / <Gamma> follow Porter-Thomas,
        P(y) = (2 pi y)^(-1/2) exp(-y/2)      (chi^2 with one degree of freedom)
  * level spacings s (unfolded) follow the GOE Wigner surmise,
        P(s) = (pi/2) s exp(-pi s^2 / 4)

A claim of "significant deviation from orthogonal invariance" is a goodness-of-fit
statement, so it needs the sample size and the power.  This script gives the KS
critical values and the power to detect a tilted width distribution.
"""
from __future__ import annotations

import numpy as np
from scipy.special import erf
from scipy.stats import kstest

rng = np.random.default_rng(20261130)


def pt_cdf(y):
    """CDF of Porter-Thomas on y >= 0."""
    y = np.asarray(y, float)
    out = np.zeros_like(y)
    m = y > 0
    out[m] = erf(np.sqrt(y[m] / 2))
    return out


def wigner_sample(n):
    """Sample the GOE Wigner surmise by inverse CDF."""
    u = rng.random(n)
    # invert F(s) = 1 - exp(-pi s^2/4)
    return np.sqrt(-4 * np.log(1 - u) / np.pi)


def pt_sample(n, tilt=1.0):
    z = rng.standard_normal(n)
    return np.abs(z) ** (2 * tilt)


def main():
    print("Porter-Thomas: P(y) = (2 pi y)^-1/2 exp(-y/2), <y>=1")
    print("GOE Wigner:    P(s) = (pi/2) s exp(-pi s^2/4), <s>=1")
    print()
    print("KS critical value at alpha=0.01 (asymptotic 1.63/sqrt(N)):")
    for n in (25, 50, 100, 200, 400):
        print(f"  N={n:4d}: {1.63 / np.sqrt(n):.3f}")
    print()
    print("Power to reject Porter-Thomas at alpha=0.01, tilt y -> y^0.8:")
    for n in (25, 50, 100, 200, 400):
        rej = 0
        trials = 400
        for _ in range(trials):
            s = pt_sample(n, tilt=0.8)
            if kstest(s, pt_cdf).pvalue < 0.01:
                rej += 1
        print(f"  N={n:4d}: power = {rej / trials:.3f}")
    print()
    print("Power to reject Porter-Thomas at alpha=0.01, tilt y -> y^1.25:")
    for n in (25, 50, 100, 200, 400):
        rej = 0
        trials = 400
        for _ in range(trials):
            s = pt_sample(n, tilt=1.25)
            if kstest(s, pt_cdf).pvalue < 0.01:
                rej += 1
        print(f"  N={n:4d}: power = {rej / trials:.3f}")
    print()
    ss = wigner_sample(20000)
    print(f"Wigner sample: mean {ss.mean():.4f}, var {ss.var():.4f} "
          f"(theory 1, {4 / np.pi - 1:.4f})")


if __name__ == "__main__":
    main()

"""Illustration at finite n, L = 3 (not part of the proof).

Writing z_i for the nontrivial Fourier coefficient of observation i, the quasi-MLE is
max |sum w^{l_i} z_i|^2 with w = exp(2 pi i/3); it is computed exactly by an angular sweep.
The SDP point is X_ij = g(arg z_i - arg z_j) with g(t) = sum_m g_m exp(i(1+3m)t), g_m >= 0
(so X is PSD) and g(t) inside the triangle conv{1, w, w^2} (so all blocks are nonnegative).
"""
import itertools
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(1)
w = np.exp(2j * np.pi / 3)


def mle(z):
    ph = [np.angle(z * w ** k) for k in range(3)]
    crit = np.sort(np.concatenate([(p + s * np.pi / 3) % (2 * np.pi) for p in ph for s in (1, -1)]))
    crit = crit[crit <= 2 * np.pi / 3 + 1e-9]
    best = 0.0
    r = z[:, None] * w ** np.arange(3)[None, :]
    for t in np.concatenate([[0], (crit[1:] + crit[:-1]) / 2, crit + 1e-12]):
        lab = np.argmax((r * np.exp(-1j * t)).real, axis=1)
        best = max(best, abs(r[np.arange(len(z)), lab].sum()) ** 2)
    return best


z = rng.normal(size=7) + 1j * rng.normal(size=7)
brute = max(abs(sum(a * w ** k for a, k in zip(z, (0,) + c))) ** 2 for c in itertools.product(range(3), repeat=6))
assert abs(mle(z) - brute) < 1e-9

ms = np.arange(-12, 13)
th = np.linspace(0, 2 * np.pi, 6001)
A = np.vstack([np.cos((1 + 3 * ms)[None, :] * th[:, None] - np.pi / 3 - 2 * np.pi * r / 3) for r in range(3)])
res = linprog(-(ms == 0).astype(float), A_ub=A, b_ub=0.4985 * np.ones(len(A)),
              A_eq=np.ones((1, len(ms))), b_eq=[0.995], bounds=(0, None))
gm = res.x
for sig, x in [(1.0, 0.0), (3.0, 1.0), (2.0, 1.0)]:
    for n in [60, 200, 600, 2000]:
        z = x + sig * (rng.normal(size=n) + 1j * rng.normal(size=n)) / np.sqrt(2)
        t = np.angle(z)
        X = sum(g * np.exp(1j * (1 + 3 * m) * (t[:, None] - t[None, :])) for g, m in zip(gm, ms))
        np.fill_diagonal(X, 1.0)
        block = min(((1 + 2 * (X * w ** -k).real) / 3 + np.eye(n)).min() for k in range(3))
        assert block > 0 and (n > 600 or np.linalg.eigvalsh(X)[0] > 0)
        print(f"sigma={sig} signal={x} n={n}: quasi-MLE {mle(z):.1f}, feasible SDP point {(z.conj() @ X @ z).real:.1f}")

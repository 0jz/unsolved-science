#!/usr/bin/env python3
"""1D Fourier phase retrieval non-uniqueness count. Stdlib only.
A length-n complex signal is a polynomial of degree n-1; reflecting any subset of its
n-1 roots z -> 1/conj(z) (then rescaling) keeps the autocorrelation (= |Fourier|^2) unchanged.
We build all 2^(n-1) root-reflection variants for a random signal, check the autocorrelation
numerically, and count distinct signals up to global phase."""
import json, random


def polyroots(c):  # Durand-Kerner; c low->high order
    n = len(c) - 1
    a = [x / c[-1] for x in c]
    r = [(0.4 + 0.9j) ** k for k in range(n)]
    for _ in range(500):
        for i in range(n):
            p = sum(a[k] * r[i] ** k for k in range(n + 1))
            q = 1
            for j in range(n):
                if j != i:
                    q *= r[i] - r[j]
            r[i] -= p / q
    return r


def fromroots(rts):
    p = [1 + 0j]
    for z in rts:
        p = [(p[k - 1] if k > 0 else 0) - z * (p[k] if k < len(p) else 0)
             for k in range(len(p) + 1)]
    return p


def autocorr(c):
    n = len(c)
    return [sum(c[k + s] * c[k].conjugate() for k in range(n - s)) for s in range(n)]


rnd = random.Random(7)
out = {}
for n in (3, 4, 5, 6, 7):
    c = [complex(rnd.gauss(0, 1), rnd.gauss(0, 1)) for _ in range(n)]
    rts = polyroots(c)
    A = autocorr(c)
    keys = []
    maxerr = 0.0
    for mask in range(2 ** (n - 1)):
        rr = [1 / z.conjugate() if mask >> i & 1 else z for i, z in enumerate(rts)]
        q = fromroots(rr)
        k = (A[0].real / autocorr(q)[0].real) ** 0.5
        q = [x * k for x in q]
        maxerr = max(maxerr, max(abs(a - b) for a, b in zip(A, autocorr(q))))
        ph = q[0] / abs(q[0])
        q = [x / ph for x in q]
        keys.append(tuple((round(x.real, 5), round(x.imag, 5)) for x in q))
    out[f"n={n}"] = dict(variants=2 ** (n - 1), distinct_up_to_phase=len(set(keys)),
                         max_autocorr_error=maxerr)
print(json.dumps(out, indent=1))

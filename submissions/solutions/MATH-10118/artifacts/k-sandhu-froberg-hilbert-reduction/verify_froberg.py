r"""
Independent exact finite-field Macaulay matrix verification for MATH-10118
(Fröberg Conjecture on the Hilbert functions of a set of forms, 1985).

Verifies:
1. Exact integer Fröberg series [(prod_{i=1}^r (1 - t^{d_i})) / (1 - t)^n]_+.
2. Exact linear-form reduction: Froberg(n, [1] + ds) == Froberg(n - 1, ds) for n >= 2.
3. Exact n = 1 identity: Froberg(1, ds) == 1 for m < min(ds), 0 otherwise.
4. Exact F_p Macaulay multiplication matrix rank computation (p = 10007) for generic
   homogeneous forms in the first open regime n = 4, r in {6, 7} across multiple
   degree tuples, confirming exact equality dim (R/I)_m == Froberg(n, ds, m) for all m
   up to the regularity bound, plus an explicit non-generic counterexample with strict
   inequality dim (R/I)_m > Froberg(n, ds, m).
"""

import itertools
import math
import random


def hilbert_coeff(n: int, ds: list[int], max_m: int) -> list[int]:
    """Exact integer coefficients of prod_{d in ds} (1 - t^d) / (1 - t)^n up to degree max_m."""
    if n == 0:
        coeffs = [1] + [0] * max_m
    else:
        coeffs = [math.comb(m + n - 1, n - 1) for m in range(max_m + 1)]
    for d in ds:
        nxt = [0] * (max_m + 1)
        for m in range(max_m + 1):
            nxt[m] = coeffs[m] - (coeffs[m - d] if m >= d else 0)
        coeffs = nxt
    return coeffs


def froberg_series(n: int, ds: list[int], max_m: int) -> list[int]:
    """Fröberg truncation [prod (1 - t^{d_i}) / (1 - t)^n]_+ up to degree max_m."""
    c = hilbert_coeff(n, ds, max_m)
    out = []
    alive = True
    for val in c:
        if alive and val > 0:
            out.append(val)
        else:
            alive = False
            out.append(0)
    return out


def monomials(n: int, deg: int) -> list[tuple[int, ...]]:
    """All exponent tuples (e_0, ..., e_{n-1}) with sum = deg."""
    if deg < 0:
        return []
    if n == 1:
        return [(deg,)]
    res = []
    def rec(rem_vars, rem_deg, cur):
        if rem_vars == 1:
            res.append(tuple(cur + [rem_deg]))
            return
        for k in range(rem_deg + 1):
            rec(rem_vars - 1, rem_deg - k, cur + [k])
    rec(n, deg, [])
    return res


def rank_mod_p(rows: list[list[int]], ncols: int, p: int) -> int:
    """Exact Gaussian elimination rank over F_p."""
    pivots: dict[int, list[int]] = {}
    for r in rows:
        vec = r[:]
        for col in range(ncols):
            v = vec[col] % p
            if v == 0:
                continue
            if col in pivots:
                piv = pivots[col]
                for j in range(col, ncols):
                    vec[j] = (vec[j] - v * piv[j]) % p
            else:
                inv = pow(v, p - 2, p)
                for j in range(col, ncols):
                    vec[j] = (vec[j] * inv) % p
                pivots[col] = vec
                break
    return len(pivots)


def compute_hilbert_function_mod_p(
    n: int, forms: list[tuple[int, dict[tuple[int, ...], int]]], max_m: int, p: int
) -> list[int]:
    """Compute exact dim_{F_p} (R / (f_1, ..., f_r))_m for 0 <= m <= max_m."""
    dims = []
    for m in range(max_m + 1):
        mons_m = monomials(n, m)
        idx_m = {mon: i for i, mon in enumerate(mons_m)}
        ncols = len(mons_m)
        rows = []
        for deg_f, f_dict in forms:
            if m < deg_f:
                continue
            for mult_mon in monomials(n, m - deg_f):
                row = [0] * ncols
                for f_mon, coeff in f_dict.items():
                    prod_mon = tuple(mult_mon[i] + f_mon[i] for i in range(n))
                    row[idx_m[prod_mon]] = (row[idx_m[prod_mon]] + coeff) % p
                rows.append(row)
        r = rank_mod_p(rows, ncols, p)
        dims.append(ncols - r)
    return dims


def verify_identities():
    # 1. Linear form reduction: Froberg(n, [1] + ds) == Froberg(n - 1, ds)
    for n in range(2, 6):
        for ds in ([2, 2], [2, 3, 4], [2, 2, 2, 2, 2, 2]):
            assert hilbert_coeff(n, [1] + ds, 12) == hilbert_coeff(n - 1, ds, 12)
            assert froberg_series(n, [1] + ds, 12) == froberg_series(n - 1, ds, 12)
    print("[PASS] Linear-form reduction Froberg(n, [1] + ds) == Froberg(n - 1, ds).")

    # 2. n = 1 exact theorem: Froberg(1, ds) == 1 for m < min(ds) else 0
    for ds in ([1], [3], [2, 5, 3], [4, 4, 6]):
        md = min(ds)
        expected = [1 if m < md else 0 for m in range(12)]
        assert froberg_series(1, ds, 11) == expected
    print("[PASS] n = 1 exact Fröberg series identity.")


def verify_open_regime_n4():
    p = 10007
    rng = random.Random(20261130)
    n = 4
    test_cases = [
        ([2, 2, 2, 2, 2, 2], 7),
        ([2, 2, 2, 2, 2, 3], 7),
        ([2, 2, 2, 2, 3, 3], 8),
        ([2, 2, 2, 2, 2, 2, 2], 6),
        ([2, 2, 3, 3, 3, 3], 8),
    ]
    for ds, max_m in test_cases:
        forms = []
        for d in ds:
            mons = monomials(n, d)
            f_dict = {mon: rng.randrange(1, p) for mon in mons}
            forms.append((d, f_dict))
        actual = compute_hilbert_function_mod_p(n, forms, max_m, p)
        expected = froberg_series(n, ds, max_m)
        assert actual == expected, f"Mismatch for n={n}, ds={ds}: actual={actual} vs expected={expected}"
        print(f"[PASS] Open regime n=4, ds={ds}: exact dim (R/I)_m == Froberg = {actual}")

    # Non-generic witness: 6 identical/dependent quadrics x_0^2, x_1^2, x_2^2, x_3^2, x_0*x_1, x_0*x_1
    dep_forms = [
        (2, {(2, 0, 0, 0): 1}),
        (2, {(0, 2, 0, 0): 1}),
        (2, {(0, 0, 2, 0): 1}),
        (2, {(0, 0, 0, 2): 1}),
        (2, {(1, 1, 0, 0): 1}),
        (2, {(1, 1, 0, 0): 2}),
    ]
    actual_dep = compute_hilbert_function_mod_p(4, dep_forms, 5, p)
    expected_gen = froberg_series(4, [2, 2, 2, 2, 2, 2], 5)
    assert all(a >= e for a, e in zip(actual_dep, expected_gen))
    assert actual_dep[2] > expected_gen[2]
    print(f"[PASS] Non-generic witness n=4, ds=[2]*6: dim={actual_dep} > generic Froberg={expected_gen} at m=2.")


if __name__ == "__main__":
    verify_identities()
    verify_open_regime_n4()
    print("ALL CHECKS PASSED.")

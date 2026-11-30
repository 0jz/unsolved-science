r"""
Independent exact-algebraic verification for ARXC-30162
(Ding & Helleseth's 8th Open Problem: optimal ternary cyclic codes C_{(1, 3^h + 13)}).

Verifies over F_3 (using sympy.polys.galoistools exact finite-field arithmetic):
1. General rational-function reduction identities for Q2 and Q3 (common factors over F_3
   factor into linear and irreducible cubic polynomials, hence have no roots in F_{3^m} \ F_3
   whenever m >= 5 is prime).
2. Exact F_3 irreducible factorizations for the infinite families:
   - h = 3 (and cyclotomic dual h = m - 1, via 3*e ≡ 40 mod (3^m - 1)): all primes m >= 5
   - h = 4 (e = 94): all primes m >= 5
   - h = 5 (e = 256): all primes m >= 7
   - h = m - 2 (via 3^2*e ≡ 118 mod (3^m - 1)): all primes m >= 5
   - h = m - 3 (via 3^3*e ≡ 352 mod (3^m - 1)): all primes m >= 7
3. Cyclotomic coset condition e not in C_1 and |C_e| = m for all primes 5 <= m <= 53
   and all 3 <= h <= m - 1.
4. Direct exhaustive finite-field check of Q2 and Q3 in F_{3^5} and F_{3^7} for all 3 <= h <= m - 1.
"""

from sympy import ZZ, isprime
import sympy as sp
from sympy.polys.galoistools import gf_factor


def poly_x_plus_1_pow_f3(e: int) -> list[int]:
    """Return high-degree-first coefficients of (x + 1)^e over F_3 via Lucas/Frobenius."""
    res = [1]  # low-degree first
    base_deg = 1
    n = e
    while n > 0:
        d = n % 3
        for _ in range(d):
            nxt = [0] * (len(res) + base_deg)
            for i, c in enumerate(res):
                if c:
                    nxt[i] = (nxt[i] + c) % 3
                    nxt[i + base_deg] = (nxt[i + base_deg] + c) % 3
            res = nxt
        n //= 3
        base_deg *= 3
    return res[::-1]


def factor_q2_q3_over_f3(e: int):
    """Factor (x+1)^e + x^e + 1 and (x+1)^e - x^e - 1 over F_3."""
    p1 = poly_x_plus_1_pow_f3(e)
    xe = [1] + [0] * e
    one = [0] * e + [1]
    q2 = [(p1[i] + xe[i] + one[i]) % 3 for i in range(e + 1)]
    q3 = [(p1[i] - xe[i] - one[i]) % 3 for i in range(e + 1)]
    while q2 and q2[0] == 0:
        q2.pop(0)
    while q3 and q3[0] == 0:
        q3.pop(0)
    _, f2 = gf_factor(q2, 3, ZZ)
    _, f3 = gf_factor(q3, 3, ZZ)
    return f2, f3


def verify_general_reduction_identities():
    x = sp.Symbol("x")
    y = sp.Symbol("y")  # represents x^(3^h)

    # Over F_3, (x+1)^(3^h + 13) = (x^(3^h) + 1)*(x+1)^13 = (y + 1)*(x+1)^13
    p13 = sp.Poly((x + 1) ** 13, x, modulus=3)
    # Q2: (y + 1)*(x+1)^13 + y*x^13 + 1
    q2_expr = sp.expand((y + 1) * p13.as_expr() + y * x**13 + 1)
    g_plus = (x - 1) * (x**3 + x**2 + x - 1) * (x**3 - x**2 - x - 1)
    q2_red = -(y * (x**6 + x**4 - x + 1) - (x**6 - x**5 + x**2 + 1))
    diff2 = sp.Poly(q2_expr - sp.expand(g_plus * q2_red), x, y, modulus=3)
    assert diff2.is_zero, f"Q2 reduction identity failed: {diff2}"

    # Q3: (y + 1)*(x+1)^13 - y*x^13 - 1
    q3_expr = sp.expand((y + 1) * p13.as_expr() - y * x**13 - 1)
    g_minus = (x**3 - x - 1) * (x**3 + x**2 - 1)
    q3_red = y * (x**6 - x**5 + x**2 + 1) - (-x**7 - x**5 + x**2 - x)
    diff3 = sp.Poly(q3_expr - sp.expand(g_minus * q3_red), x, y, modulus=3)
    assert diff3.is_zero, f"Q3 reduction identity failed: {diff3}"

    # Confirm all nonlinear factors of g_plus and g_minus are irreducible cubics over F_3
    for poly_list in ([1, 1, 1, 2], [1, 2, 2, 2], [1, 0, 2, 2], [1, 1, 0, 2]):
        _, facs = gf_factor(poly_list, 3, ZZ)
        assert len(facs) == 1 and facs[0][1] == 1 and len(facs[0][0]) - 1 == 3

    print("[PASS] General Q2/Q3 rational-function reduction identities & cubic irreducibility over F_3.")


def verify_infinite_families():
    families = [
        ("h=3 and h=m-1 (3*e ≡ 40)", 40, 5),
        ("h=4", 94, 5),
        ("h=5", 256, 7),
        ("h=m-2 (9*e ≡ 118)", 118, 5),
        ("h=m-3 (27*e ≡ 352)", 352, 7),
    ]
    for label, e, min_prime in families:
        f2, f3 = factor_q2_q3_over_f3(e)
        d2 = sorted([(len(f) - 1, mult) for f, mult in f2])
        d3 = sorted([(len(f) - 1, mult) for f, mult in f3])
        # Check unique linear factor: (x - 1) for Q2, x for Q3
        lin2 = [f for f, _ in f2 if len(f) == 2]
        lin3 = [f for f, _ in f3 if len(f) == 2]
        assert lin2 == [[1, 2]], f"{label}: unexpected Q2 linear factors {lin2}"
        assert lin3 == [[1, 0]], f"{label}: unexpected Q3 linear factors {lin3}"
        # Check NO irreducible factor has prime degree >= min_prime
        bad2 = [d for d, _ in d2 if d >= min_prime and isprime(d)]
        bad3 = [d for d, _ in d3 if d >= min_prime and isprime(d)]
        assert not bad2 and not bad3, f"{label}: found prime factor degrees >= {min_prime}: {bad2}, {bad3}"
        print(f"[PASS] {label} (e={e}): no prime factor degree >= {min_prime}")
        print(f"       Q2 factor degrees: {d2}")
        print(f"       Q3 factor degrees: {d3}")


def verify_cyclotomic_cosets():
    primes = [m for m in range(5, 54) if isprime(m)]
    checked = 0
    for m in primes:
        mod = 3**m - 1
        c1 = {(3**k) % mod for k in range(m)}
        for h in range(3, m):
            e = 3**h + 13
            assert e % 2 == 0
            assert (e % mod) not in c1
            ce = {(e * pow(3, k, mod)) % mod for k in range(m)}
            assert len(ce) == m, f"m={m}, h={h}: |C_e|={len(ce)} != {m}"
            checked += 1
    print(f"[PASS] Cyclotomic coset checks (e even, e not in C_1, |C_e| = m) for {checked} pairs (5 <= m <= 53 prime).")


def verify_small_finite_fields():
    # Irreducible polynomials over F_3 of degree 5 and 7:
    # m = 5: x^5 + 2*x + 1 (check irreducible)
    # m = 7: x^7 + 2*x^2 + 1 (check irreducible)
    def poly_mul_mod(a, b, mod_poly):
        deg = len(mod_poly) - 1
        out = [0] * (2 * deg - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        out[i + j] = (out[i + j] + ai * bj) % 3
        # reduce from top
        for i in range(len(out) - 1, deg - 1, -1):
            c = out[i]
            if c:
                for k in range(deg + 1):
                    out[i - deg + k] = (out[i - deg + k] - c * mod_poly[k]) % 3
        return tuple(out[:deg])

    def poly_pow_mod(base, exp, mod_poly):
        deg = len(mod_poly) - 1
        res = (1,) + (0,) * (deg - 1)
        b = base
        e = exp
        while e > 0:
            if e & 1:
                res = poly_mul_mod(res, b, mod_poly)
            e >>= 1
            if e:
                b = poly_mul_mod(b, b, mod_poly)
        return res

    # Low-degree-first irreducible polynomials over F_3:
    # m=5: x^5 + 2x + 1 -> [1, 2, 0, 0, 0, 1]
    # m=7: x^7 + 2x^2 + 1 -> [1, 0, 2, 0, 0, 0, 0, 1]
    for m, mod_poly_hi in [(5, [1, 0, 0, 0, 2, 1]), (7, [1, 0, 0, 0, 0, 2, 0, 1])]:
        _, facs = gf_factor(mod_poly_hi, 3, ZZ)
        assert len(facs) == 1 and facs[0][1] == 1, f"Not irreducible for m={m}"
        mod_poly = mod_poly_hi[::-1]
        zero = (0,) * m
        one = (1,) + (0,) * (m - 1)

        # Enumerate all 3^m elements of F_{3^m}
        elems = []
        for idx in range(3**m):
            v = []
            t = idx
            for _ in range(m):
                v.append(t % 3)
                t //= 3
            elems.append(tuple(v))

        for h in range(3, m):
            e = 3**h + 13
            q2_sols = []
            q3_sols = []
            for x in elems:
                xp1 = ((x[0] + 1) % 3,) + x[1:]
                xe = poly_pow_mod(x, e, mod_poly)
                xp1e = poly_pow_mod(xp1, e, mod_poly)
                s2 = tuple((xp1e[i] + xe[i] + one[i]) % 3 for i in range(m))
                s3 = tuple((xp1e[i] - xe[i] - one[i]) % 3 for i in range(m))
                if s2 == zero:
                    q2_sols.append(x)
                if s3 == zero:
                    q3_sols.append(x)
            assert q2_sols == [one], f"m={m}, h={h}: Q2 sols = {q2_sols}"
            assert q3_sols == [zero], f"m={m}, h={h}: Q3 sols = {q3_sols}"
        print(f"[PASS] Exhaustive F_{{3^{m}}} check of Q2 and Q3 for all 3 <= h <= {m - 1}.")


if __name__ == "__main__":
    verify_general_reduction_identities()
    verify_infinite_families()
    verify_cyclotomic_cosets()
    verify_small_finite_fields()
    print("ALL CHECKS PASSED.")

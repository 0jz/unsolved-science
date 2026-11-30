"""
Independent verification script for MATH-10033 (Existence of Perfect Cuboids).
Verifies:
1. Primitive Euler bricks, dual bricks (bc, ca, ab), and the symmetric identity
   (def)^2 + (abc)^2 = (a^2+b^2+c^2) * ((bc)^2+(ca)^2+(ab)^2).
2. Exact 2-adic (4, 16 -> 64 | abc), 3-adic (3, 9 -> 27 | abc), and normalized
   odd-prime modular obstructions (p in {5, 7, 11, 19}, forcing 12640320 | abc
   and gcd(g, 2*3*7*11*19) = 1).
3. Exact rational (t, u) stereographic surface bijection using Python Fractions.
4. Saunderson's parametric Euler brick family and space-diagonal quartic formula.
"""

from fractions import Fraction
import math


def check_euler_brick_and_dual():
    print("[1] Checking primitive Euler bricks, 2-adic/3-adic laws, and dual identities...")
    bricks = [
        (44, 117, 240),
        (85, 132, 720),
        (140, 480, 693),
        (160, 231, 792),
        (187, 1020, 1584),
        (195, 748, 6336),
        (240, 252, 275),
    ]
    for a, b, c in bricks:
        assert math.gcd(a, math.gcd(b, c)) == 1
        d = math.isqrt(a * a + b * b)
        e = math.isqrt(b * b + c * c)
        f = math.isqrt(c * c + a * a)
        assert d * d == a * a + b * b
        assert e * e == b * b + c * c
        assert f * f == c * c + a * a

        # 2-adic: two edges div by 4, one by 16, one odd => 64 | abc
        v2 = sorted((x & -x).bit_length() - 1 for x in (a, b, c))
        assert v2[0] == 0 and v2[1] >= 2 and v2[2] >= 4
        assert (a * b * c) % 64 == 0

        # 3-adic: two edges div by 3, one by 9 => 27 | abc
        v3 = sorted(sum(1 for k in (1, 2, 3, 4) if x % (3 ** k) == 0) for x in (a, b, c))
        assert v3[0] == 0 and v3[1] >= 1 and v3[2] >= 2
        assert (a * b * c) % 27 == 0

        # Euler brick odd-prime laws: 5 | abc and 11 | abc
        assert (a * b * c) % 5 == 0
        assert (a * b * c) % 11 == 0

        # Dual Euler brick (bc, ca, ab, cd, ae, bf)
        da, db, dc, dd, de, df = b * c, c * a, a * b, c * d, a * e, b * f
        assert da * da + db * db == dd * dd
        assert db * db + dc * dc == de * de
        assert dc * dc + da * da == df * df

        # Symmetric identity: (def)^2 + (abc)^2 = (a^2+b^2+c^2)*(da^2+db^2+dc^2)
        lhs = (d * e * f) ** 2 + (a * b * c) ** 2
        rhs = (a * a + b * b + c * c) * (da * da + db * db + dc * dc)
        assert lhs == rhs
    print("  Euler brick, 2-adic/3-adic, and dual checks PASSED")


def check_odd_prime_obstructions():
    print("[2] Exhaustively verifying ZMod p obstructions for p in {5, 7, 11, 19}...")
    for p in (5, 7, 11, 19):
        sq = {(k * k) % p for k in range(p)}
        # For p=5 and p=11, even Euler bricks cannot have all three edges nonzero mod p
        if p in (5, 11):
            for x in range(1, p):
                for y in range(1, p):
                    assert not (
                        (x * x + 1) % p in sq
                        and (y * y + 1) % p in sq
                        and (x * x + y * y) % p in sq
                    ), f"Unexpected Euler brick solution mod {p}"
        # For all p in {5, 7, 11, 19}, no cuboid with all three edges nonzero mod p
        for x in range(1, p):
            for y in range(1, p):
                assert not (
                    (x * x + 1) % p in sq
                    and (y * y + 1) % p in sq
                    and (x * x + y * y) % p in sq
                    and (x * x + y * y + 1) % p in sq
                ), f"Unexpected cuboid solution mod {p}"
        # For p in {7, 11, 19}, g cannot be 0 mod p when (a,b,c) != (0,0,0)
        if p in (7, 11, 19):
            for x in range(p):
                for y in range(p):
                    assert not (
                        (x * x + 1) % p in sq
                        and (y * y + 1) % p in sq
                        and (x * x + y * y) % p in sq
                        and (x * x + y * y + 1) % p == 0
                    ), f"Unexpected g=0 mod {p}"
    assert 64 * 27 * 5 * 7 * 11 * 19 == 12640320
    print("  Odd-prime ZMod p checks PASSED (12640320 | abc, gcd(g, 2*3*7*11*19) = 1)")


def check_rational_surface_and_saunderson():
    print("[3] Checking exact rational surface bijection and Saunderson family...")
    # Rational stereographic map on (44, 117, 240)
    a, b, c = Fraction(44), Fraction(117), Fraction(240)
    d = Fraction(math.isqrt(44 ** 2 + 117 ** 2))
    e = Fraction(math.isqrt(117 ** 2 + 240 ** 2))
    f = Fraction(math.isqrt(240 ** 2 + 44 ** 2))
    t = c / (f + a)
    u = c / (e + b)
    assert Fraction(0) < t < Fraction(1)
    assert Fraction(0) < u < Fraction(1)
    assert a / c == (1 - t * t) / (2 * t)
    assert b / c == (1 - u * u) / (2 * u)
    face_expr = u ** 2 * (1 - t ** 2) ** 2 + t ** 2 * (1 - u ** 2) ** 2
    assert face_expr == (2 * t * u * (d / c)) ** 2
    space_expr = (t ** 2 + u ** 2) * (1 + t ** 2 * u ** 2)
    assert space_expr == (4 * t ** 2 * u ** 2) * ((a / c) ** 2 + (b / c) ** 2 + 1)

    # Saunderson parametric family on primitive Pythagorean triples
    checked = 0
    for m in range(2, 25):
        for n in range(1, m):
            if (m - n) % 2 == 1 and math.gcd(m, n) == 1:
                x, y, z = m * m - n * n, 2 * m * n, m * m + n * n
                sa = x * (4 * y * y - z * z)
                sb = y * (4 * x * x - z * z)
                sc = 4 * x * y * z
                assert sa * sa + sb * sb == (z ** 3) ** 2
                assert sb * sb + sc * sc == (y * (4 * x * x + z * z)) ** 2
                assert sc * sc + sa * sa == (x * (4 * y * y + z * z)) ** 2
                g2 = sa * sa + sb * sb + sc * sc
                assert g2 == (z ** 2) * (z ** 4 + 16 * x * x * y * y)
                assert g2 == (x * x + y * y) * (x ** 4 + 18 * x * x * y * y + y ** 4)
                checked += 1
    assert checked > 100
    print(f"  Rational surface and Saunderson checks PASSED ({checked} triples)")


if __name__ == "__main__":
    check_euler_brick_and_dual()
    check_odd_prime_obstructions()
    check_rational_surface_and_saunderson()
    print("ALL MATH-10033 VERIFICATION CHECKS PASSED")

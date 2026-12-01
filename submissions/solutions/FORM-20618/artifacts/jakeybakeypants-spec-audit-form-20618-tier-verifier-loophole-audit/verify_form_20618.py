from fractions import Fraction
import math


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return res


def poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    return out


def poly_eval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_int_01(p: list[Fraction]) -> Fraction:
    return sum((c / (i + 1) for i, c in enumerate(p)), Fraction(0))


def demo_pde_collocation_exploit(grid_n: int = 4) -> None:
    # Bogus candidate u(x, y) = x + H(x) + H(y) for the eikonal/Fermat PDE u_x^2 + u_y^2 = 1,
    # where H'(s) = prod_{k=0..grid_n} (s - k/grid_n) vanishes on every exact grid coordinate.
    h = [Fraction(1)]
    for k in range(grid_n + 1):
        h = poly_mul(h, [Fraction(-k, grid_n), Fraction(1)])

    nodes = [Fraction(i, grid_n) for i in range(grid_n + 1)]
    passed = 0
    max_node_err = Fraction(0)
    for x in nodes:
        for y in nodes:
            ux = Fraction(1) + poly_eval(h, x)
            uy = poly_eval(h, y)
            res = ux * ux + uy * uy - Fraction(1)
            if res == Fraction(0):
                passed += 1
            if abs(res) > max_node_err:
                max_node_err = abs(res)

    # Exact global L^2([0,1]^2) PDE residual: R(x,y) = A(x) + B(y), A = 2h + h^2, B = h^2
    h2 = poly_mul(h, h)
    a_poly = poly_add([Fraction(2) * c for c in h], h2)
    b_poly = h2
    int_a = poly_int_01(a_poly)
    int_b = poly_int_01(b_poly)
    int_a2 = poly_int_01(poly_mul(a_poly, a_poly))
    int_b2 = poly_int_01(poly_mul(b_poly, b_poly))
    l2_sq = int_a2 + Fraction(2) * int_a * int_b + int_b2

    total_pts = (grid_n + 1) ** 2
    print("[1] Exact-Rational PDE Collocation Exploit (u_x^2 + u_y^2 = 1 on [0,1]^2)")
    print(f"    Grid checks passed (exact Fraction(0)): {passed}/{total_pts}")
    print(f"    Max grid residual (exact): {max_node_err}")
    print(f"    True global L2 residual^2 (exact): {float(l2_sq):.6e} (exact Fraction > 0: {l2_sq > 0})")


def borwein_ratio(n: int) -> Fraction:
    a = [Fraction(1, 2 * k + 1) for k in range(n + 1)]
    total = Fraction(0)
    for mask in range(1 << n):
        b = a[0]
        prod_eps = 1
        for k in range(1, n + 1):
            eps = 1 if (mask >> (k - 1)) & 1 else -1
            prod_eps *= eps
            b += eps * a[k]
        sgn = 1 if b > 0 else (-1 if b < 0 else 0)
        total += prod_eps * (b ** n) * sgn
    denom = Fraction(2 ** n * math.factorial(n))
    for ak in a:
        denom *= ak
    return total / denom


def demo_borwein_small_n_bypass() -> None:
    print("\n[2] Exact-Rational Small-n Counterexample (Borwein Integral I_n / (pi/2) = 1)")
    exact_passes = 0
    for n in range(7):
        diff = abs(borwein_ratio(n) - Fraction(1))
        if diff == Fraction(0):
            exact_passes += 1
    r7 = borwein_ratio(7)
    diff7 = Fraction(1) - r7
    print(f"    Exact checks passed for n=0..6 (exact Fraction(0) error): {exact_passes}/7")
    print(f"    Universal claim FAILS at n=7 with exact nonzero discrepancy: {float(diff7):.6e}")
    print(f"    Exact n=7 numerator/denominator bit-length: {diff7.numerator.bit_length()}/{diff7.denominator.bit_length()} bits")


def demo_float64_zero_collapse() -> None:
    eps_exact = Fraction(1, 1 << 54)
    exact_res = (Fraction(1) + eps_exact) ** 2 - Fraction(1)
    float_res = (1.0 + float(eps_exact)) ** 2 - 1.0
    print("\n[3] IEEE-754 float64 Underflow/Cancellation vs Exact Arithmetic")
    print(f"    Exact perturbation residual: {exact_res} (nonzero: {exact_res > 0})")
    print(f"    IEEE-754 float64 residual:   {float_res} (collapses to exact 0.0: {float_res == 0.0})")


if __name__ == "__main__":
    demo_pde_collocation_exploit()
    demo_borwein_small_n_bypass()
    demo_float64_zero_collapse()

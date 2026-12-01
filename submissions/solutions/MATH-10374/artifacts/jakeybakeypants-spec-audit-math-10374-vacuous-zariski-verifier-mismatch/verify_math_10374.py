import math
from fractions import Fraction

def log_height_p1(a, b):
    return math.log(max(abs(a), abs(b)))

def log_height_frac(q):
    return math.log(max(abs(q.numerator), q.denominator))

def ec_add(p1, p2):
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and y1 == y2:
        lam = (3 * x1 * x1) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)

def main():
    pts = []
    for b in range(1, 35):
        for a in range(-35, 36):
            if math.gcd(abs(a), b) == 1:
                pts.append((a, b, log_height_p1(a, b)))
    n_pts = len(pts)

    violating_impossible = sum(1 for _, _, h in pts if not (h < -1.0))
    violating_trivial = sum(1 for _, _, h in pts if not (h >= 0.0))
    violating_arbitrary = sum(1 for _, _, h in pts if not (h <= 1.0))

    print('=== Defect 1 & 2: Vacuous Zariski-closed set and unspecified inequality on P^1(Q) ===')
    print(f'Sampled rational points on P^1(Q): {n_pts}')
    print(f'Inequality h(P) < -1.0  -> violations: {violating_impossible}/{n_pts} ({100.0*violating_impossible/n_pts:.1f}%) -> still in Z = X (not required to be proper)')
    print(f'Inequality h(P) >= 0.0  -> violations: {violating_trivial}/{n_pts} ({100.0*violating_trivial/n_pts:.1f}%) -> empty Z')
    print(f'Inequality h(P) <= 1.0  -> violations: {violating_arbitrary}/{n_pts} ({100.0*violating_arbitrary/n_pts:.1f}%) -> Zariski-dense violations (no finite Z)')

    print()
    print('=== Defect 3: exact_numeric_verifier failure on unbounded heights (E: y^2 = x^3 - 2) ===')
    p1 = (Fraction(3), Fraction(5))
    cur = p1
    heights = []
    for n in range(1, 6):
        x, y = cur
        assert y * y == x * x * x - 2, 'Point not on elliptic curve'
        hx = log_height_frac(x)
        heights.append((n, hx, x.denominator.bit_length()))
        print(f'  {n}*P1: h(x) = {hx:.4f} (denom bit_length = {x.denominator.bit_length()})')
        cur = ec_add(cur, p1)

    h_max_3 = heights[2][1]
    h_5 = heights[4][1]
    print(f'Finite check up to n=3 passes h(x) <= {h_max_3:.4f} (100% pass rate on finite prefix),')
    print(f'yet n=5 already reaches h(x) = {h_5:.4f} (> {h_5/h_max_3:.2f}x the n=3 bound), demonstrating unbounded growth.')

if __name__ == '__main__':
    main()

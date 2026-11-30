"""Exact PH certificates for the Commault--Mocanu cubic all-pole family.

Run without arguments for fixed regression cases or pass a b c as fractions.
Only the standard library is needed. All coordinates and rates are rational.
"""

import argparse
from fractions import Fraction as F


def require(condition, message):
    if not condition:
        raise ValueError(message)


def multiply(z, u):
    x, y = z
    v, w = u
    return x * v - y * w, x * w + y * v


def difference(z, u):
    return z[0] - u[0], z[1] - u[1]


def cross(z, u):
    return z[0] * u[1] - z[1] * u[0]


def apply(rows, vector):
    return [sum(value * vector[j] for j, value in row.items()) for row in rows]


def polygon(d, b):
    # Powers of exp(2i atan(d/b)). Every step turns strictly less than pi.
    denom = b * b + d * d
    step = ((b * b - d * d) / denom, 2 * b * d / denom)
    points = [(F(1), F(0))]
    while True:
        previous = points[-1]
        new = multiply(previous, step)
        # First upward crossing of the positive real axis, including equality.
        if previous[1] < 0 <= new[1]:
            return points
        points.append(new)


def conservative_generator(points, d, b):
    n = len(points)
    rate = (d * d + b * b) / (2 * d)
    rows = [{i: -rate, i + 1: rate} for i in range(n - 1)]
    last = points[-1]
    forward = difference(points[0], last)
    backward = difference(points[-2], last)
    velocity = multiply((-d, b), last)
    area = cross(forward, backward)
    require(area > 0, "last vertex must be strictly convex")
    p = cross(velocity, backward) / area
    q = cross(forward, velocity) / area
    require(p > 0 and q >= 0, "invalid closing rates")
    rows.append({n - 1: -(p + q), 0: p, n - 2: q})
    return rows


def complex_certificate(a, b, c):
    d = a - c
    points = polygon(d, b)
    rows = conservative_generator(points, d, b)
    xs, ys = zip(*points)
    require(all(x*x + y*y == 1 for x, y in points), "off-circle coordinate")
    require(all(sum(row.values()) == 0 for row in rows), "Q row sum")
    require(apply(rows, xs) == [-d*x - b*y for x, y in points], "Qx")
    require(apply(rows, ys) == [b*x - d*y for x, y in points], "Qy")

    r = d / b
    output = [1 - x - r*y for x, y in points]
    require(output[:2] == [0, 0] and min(output[2:]) > 0, "support chord")
    # w = (cI - Q)^(-1) output via the three invariant coordinates.
    coeff = multiply((F(1), -r), (a/(a*a+b*b), b/(a*a+b*b)))
    w = [1/c - multiply(coeff, z)[0] for z in points]
    require(min(w) > 0, "potential must be positive")
    require([c*u-v for u, v in zip(w, apply(rows, w))] == output, "resolvent")
    require(w[0] == (d*d+b*b)/(c*(a*a+b*b)), "total mass factor")
    transient = []
    for i, row in enumerate(rows):
        transformed = {j: value*w[j]/w[i] for j, value in row.items()}
        transformed[i] -= c
        transient.append(transformed)
    return transient


def verify(a, b, c):
    require(a > 0 and c > 0 and b >= 0, "require a,c > 0 and b >= 0")
    if b == 0:
        transient = [{0: -c, 1: c}, {1: -a, 2: a}, {2: -a}]
    else:
        require(a > c, "a > c is necessary for genuine complex PH poles")
        transient = complex_certificate(a, b, c)
    n = len(transient)
    exits = [-sum(row.values()) for row in transient]
    require(all(row[i] < 0 for i, row in enumerate(transient)), "diagonal")
    require(all(rate >= 0 for i, row in enumerate(transient)
                for j, rate in row.items() if i != j), "off-diagonal")
    require(min(exits) >= 0 and max(exits) > 0, "absorption rates")
    # Independent whole-transfer check on the final PH matrix. Cayley on the
    # output vector, and the first three Markov parameters at initial state 0.
    v1 = apply(transient, exits)
    v2 = apply(transient, v1)
    v3 = apply(transient, v2)
    k = c * (a*a + b*b)
    require((exits[0], v1[0], v2[0]) == (0, 0, k), "initial derivatives")
    cubic2 = c + 2*a
    cubic1 = 2*a*c + a*a + b*b
    require(all(v3[i] + cubic2*v2[i] + cubic1*v1[i] + k*exits[i] == 0
                for i in range(n)), "denominator polynomial identity")
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rates", metavar="rate", type=F, nargs="*",
                        help="three rational numbers a b c")
    args = parser.parse_args()
    if args.rates:
        if len(args.rates) != 3:
            parser.error("provide a b c or no arguments")
        print("verified minimal order", verify(*args.rates))
        return
    # Includes either side of the square cutoff, its exact boundary, real
    # poles, repeated real poles, and large order close to equal decay rates.
    cases = [
        ("1", "0", "3", 3), ("2", "0", "2", 3), ("3", "1", "1", 3),
        ("2", "999/1000", "1", 4), ("2", "1", "1", 4),
        ("2", "1001/1000", "1", 5), ("2", "6/5", "1", 5),
        ("7/4", "3", "1", 13), ("11/10", "1", "1", 32),
    ]
    for a, b, c, expected in cases:
        order = verify(F(a), F(b), F(c))
        require(order == expected, "unexpected order for {}".format((a, b, c)))
        print("a={} b={} c={}  minimum={}".format(a, b, c, order))


if __name__ == "__main__":
    main()

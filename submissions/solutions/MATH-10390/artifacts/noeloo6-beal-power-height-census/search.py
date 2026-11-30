"""Enumerate primitive Beal counterexamples by the height of the power C**z."""
import argparse
import hashlib
import json
from math import gcd, isqrt


def integer_cuberoot(n):
    lo, hi = 0, 1
    while hi**3 <= n:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def factor_base(base):
    factors = []
    p = 2
    while p*p <= base:
        multiplicity = 0
        while base % p == 0:
            multiplicity += 1
            base //= p
        if multiplicity:
            factors.append((p, multiplicity))
        p = 3 if p == 2 else p + 2
    if base > 1:
        factors.append((base, 1))
    return factors


def divisors_of_power(base, exp):
    divisors = [1]
    for p, count in factor_base(base):
        previous = divisors.copy()
        multiple = 1
        for _ in range(count * exp):
            multiple *= p
            divisors.extend(d * multiple for d in previous)
    return divisors


def powers(height):
    cubes = {a**3 for a in range(1, integer_cuberoot(height) + 1)}
    other = {}
    for base in range(2, isqrt(isqrt(height)) + 1):
        value, exp = base**4, 4
        while value <= height:
            if value not in cubes:
                other.setdefault(value, (base, exp))
            exp += 1
            value *= base
    return cubes, other


def search(height):
    cubes, generators = powers(height)
    noncubes = sorted(generators)
    all_values = cubes.union(noncubes)
    identities = set()

    def record(a, b, c):
        if not (0 < a and 0 < b and a+b == c <= height
                and a in all_values and b in all_values and c in all_values):
            raise ArithmeticError((a, b, c))
        identities.add((min(a, b), max(a, b), c))

    # With one noncube, the two cubes occur either in a sum or in a difference.
    for value, (base, exp) in generators.items():
        for d in divisors_of_power(base, exp):
            v = value // d
            # For a sum d = r+s and the square root is s-r.
            # For a difference d = s-r and the square root is s+r.
            delta = 4*v - d*d
            if delta < 0 or delta % 3:
                continue
            root = isqrt(delta // 3)
            if 3*root*root != delta or (root-d) % 2 or root == d:
                continue
            r, s = abs(d-root)//2, (d+root)//2
            if root < d:
                record(r**3, s**3, value)
            elif s**3 <= height:
                record(r**3, value, s**3)

    # Two noncube summands, or a noncube summand and a noncube result with
    # a cube as the remaining summand. Every case with at least two is covered.
    for j, y in enumerate(noncubes):
        for x in noncubes[:j+1]:
            if x+y in all_values:
                record(x, y, x+y)
            if y-x in cubes:
                record(x, y-x, y)
    # The remaining case would express a positive cube as a sum of two cubes.
    return all_values, noncubes, identities


def independent_check(height, actual):
    # Directly generate all exponents from 3, then try all unordered sums.
    # This check uses neither the cube theorem nor the divisor identities.
    values = {1}
    base = 2
    while base**3 <= height:
        power = base**3
        while power <= height:
            values.add(power)
            power *= base
        base += 1
    expected = {(a, b, a+b) for a in values for b in values if a <= b and a+b in values}
    if expected != actual:
        raise ArithmeticError(f"direct search disagrees on {sorted(expected ^ actual)[:5]}")


def digest(identities):
    h = hashlib.sha256()
    for a, b, c in sorted(identities):
        h.update(f"{a},{b},{c}\n".encode("ascii"))
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", nargs="?", type=int, default=10**6)
    parser.add_argument("--report", help="write the same JSON report to this file")
    args = parser.parse_args()
    if args.height < 1:
        parser.error("height must be positive")
    values, noncubes, identities = search(args.height)
    if args.height <= 10**9:
        independent_check(args.height, identities)
    primitive = sorted((a, b, c) for a, b, c in identities if gcd(a, b) == 1)
    grouped = [0, 0, 0, 0]
    others = set(noncubes)
    for a, b, c in identities:
        grouped[sum(t in others for t in (a,b,c))] += 1
    result = {"height_inclusive": args.height, "distinct_power_values": len(values),
              "noncube_power_values": len(noncubes), "additive_triples": len(identities),
              "counts_with_0_1_2_3_noncubes": grouped, "primitive_triples": primitive,
              "sorted_triples_sha256": digest(identities)}
    formatted = json.dumps(result, indent=2) + "\n"
    print(formatted, end="")
    if args.report:
        with open(args.report, "w", encoding="utf-8") as out:
            out.write(formatted)


if __name__ == "__main__":
    main()

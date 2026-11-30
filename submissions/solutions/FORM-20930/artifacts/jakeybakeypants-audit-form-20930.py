#!/opt/homebrew/bin/python3.12
"""Audit the catalog criterion using exact arithmetic in GF(4) and GF(16)."""

import argparse
import json
from urllib.error import URLError
from urllib.request import urlopen

DOI = "10.1016/j.ffa.2026.102879"
TITLE = "On an open problem on permutation polynomials from self-reciprocal polynomials"


def multiply(a, b, modulus):
    """Multiply bit-encoded polynomials modulo a monic binary polynomial."""
    result = 0
    degree_bit = 1 << (modulus.bit_length() - 1)
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & degree_bit:
            a ^= modulus
    return result


def power(a, exponent, modulus):
    result = 1
    for _ in range(exponent):
        result = multiply(result, a, modulus)
    return result


def audit(q, modulus):
    size = q * q
    # Every nonzero residue must have an inverse before we use this as a field.
    if any(power(x, size - 1, modulus) != 1 for x in range(1, size)):
        raise ValueError("The quotient fails the field check")

    # a=b=c=1, (u,v)=(2,-1). Reduce exponents on the nonzero inputs.
    exponents = [3 + (q - 1) * j for j in (4, 3, 2, 1, 0, 2, -1)]
    values = []
    for x in range(1, size):
        value = 0
        for exponent in exponents:
            value ^= power(x, exponent % (size - 1), modulus)
        values.append(value)

    # For q=4 the unmodified expansion is a polynomial with constant term 1.
    # For q=2 all exponents are positive, so its value at zero is 0.
    if min(exponents) < 0:
        raise ValueError("This audit only uses the two polynomial instances")
    values.insert(0, sum(exponent == 0 for exponent in exponents) % 2)
    print(f"q={q}, f(0)={values[0]}, values={values}, distinct={len(set(values))}")
    return values


def check_source():
    with urlopen(f"https://api.crossref.org/works/{DOI}", timeout=15) as response:
        record = json.load(response)["message"]
    if record["DOI"].lower() != DOI or record["title"][0].casefold() != TITLE.casefold():
        raise ValueError("Crossref record does not match the cited paper")
    print(f"Crossref DOI/title verified: {DOI}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Skip the live DOI lookup")
    args = parser.parse_args()

    gf4 = audit(2, 0b111)  # z^2 + z + 1
    gf16 = audit(4, 0b10011)  # z^4 + z + 1
    if gf4 != [0, 1, 3, 2] or [gf16[x] for x in (1, 6, 7)] != [1, 1, 1]:
        raise SystemExit("Unexpected exact result")
    if len(set(gf16)) != 5:
        raise SystemExit("Unexpected GF(16) image size")
    print("PASS: the GF(4) instance permutes, while 1, z^2+z and z^2+z+1 collide in GF(16).")

    if not args.offline:
        try:
            check_source()
        except (URLError, TimeoutError, ValueError, KeyError, IndexError) as error:
            raise SystemExit(f"Live Crossref check failed: {error}") from error


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Check the four-agent source and distinguish two false acceptance criteria."""

import argparse
from fractions import Fraction as F
import json
from urllib.request import Request, urlopen

DOI = "10.1145/2988232"
CAKE = (F(0), F(1))


def check_source():
    request = Request(
        f"https://api.openalex.org/works/https://doi.org/{DOI}",
        headers={"User-Agent": "UnsolvedScience-SpecAudit-FAIR-10006/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        work = json.load(response)

    assert work["doi"].casefold() == f"https://doi.org/{DOI}"
    assert work["title"].casefold().startswith("waste makes haste")
    print(f"OpenAlex: {work['doi']} | {work['title']}")


def value(density, piece):
    total = F(0)
    for start, stop in piece:
        for left, right, height in density:
            total += height * max(F(0), min(stop, right) - max(start, left))
    return total


def equal_valuations(densities, pieces, expected):
    for density in densities:
        assert value(density, (CAKE,)) == 1
        assert all(value(density, piece) == expected for piece in pieces)


def verify_witnesses():
    parts = tuple(((F(i, 10), F(i + 1, 10)),) for i in range(4))
    densities = tuple(
        ((F(0), F(2, 5), F(5, 4)),
         (F(2, 5), F(7, 10), F(i, 6)),
         (F(7, 10), F(1), F(5, 3) - F(i, 6)))
        for i in range(1, 5)
    )
    equal_valuations(densities, parts, F(1, 8))
    for density, piece in zip(densities, parts, strict=True):
        retained = value(density, tuple(interval for share in parts for interval in share))
        assert value(density, piece) / retained == F(1, 4)
        assert value(density, piece) < F(1, 7)
    print("Connected partial division: each share is 1/4 of retained value and 1/8 of total.")

    uniform = ((F(0), F(1), F(1)),)
    scattered = tuple(
        ((F(i, 8), F(i + 1, 8)), (F(i + 4, 8), F(i + 5, 8)))
        for i in range(4)
    )
    equal_valuations((uniform,) * 4, scattered, F(1, 4))
    assert all(piece[0][1] < piece[1][0] for piece in scattered)
    print("Disconnected division: every agent receives exactly 1/4 of total value.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_source()
    verify_witnesses()


if __name__ == "__main__":
    main()

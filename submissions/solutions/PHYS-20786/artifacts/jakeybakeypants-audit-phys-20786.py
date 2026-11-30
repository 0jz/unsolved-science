#!/usr/bin/env python3
"""PHYS-20786: exact outlet equivalence for reversed reservoir rates."""

import argparse
from fractions import Fraction
import json
import re
from urllib.parse import quote
from urllib.request import Request, urlopen


REFERENCES = {
    "10.1080/02626667.2019.1620507": "Twenty-three unsolved problems in hydrology",
    "10.1029/2010wr010179": "Do internal flow measurements improve the calibration",
}


def normalize(title):
    return " ".join(re.findall(r"[a-z0-9]+", title.casefold()))


def check_references():
    for doi, expected_title in REFERENCES.items():
        request = Request(
            "https://api.crossref.org/works/" + quote(doi, safe="/"),
            headers={"User-Agent": "UnsolvedScience-PHYS-20786/1.0"},
        )
        with urlopen(request, timeout=20) as response:
            record = json.load(response)["message"]
        title = record["title"][0]
        if record["DOI"].casefold() != doi or not normalize(title).startswith(
            normalize(expected_title)
        ):
            raise ValueError(f"Unexpected Crossref record for {doi}: {title}")
        print(f"Crossref {doi}: {title}")


def route(rainfall, upstream_release, downstream_release):
    """Receive each step's inflow, then release a fixed fraction of that store."""
    upstream_stock = downstream_stock = Fraction(0)
    outlet = []
    internal = []
    for rain in rainfall:
        before = upstream_stock + downstream_stock + rain
        upstream_stock += rain
        internal_flow = upstream_release * upstream_stock
        upstream_stock -= internal_flow
        downstream_stock += internal_flow
        outlet_flow = downstream_release * downstream_stock
        downstream_stock -= outlet_flow
        assert before == upstream_stock + downstream_stock + outlet_flow
        internal.append(internal_flow)
        outlet.append(outlet_flow)
    return outlet, internal


def impulse_response(a, b, t):
    # Swapping a and b is exactly the re-indexing j = t - i.
    return a * b * sum((1 - a) ** i * (1 - b) ** (t - i) for i in range(t + 1))


def check_counterexample():
    a, b = Fraction(1, 2), Fraction(1, 4)
    unit_pulse = (1, 0, 0, 0, 0, 0, 0, 0)
    outlet, inner_ab = route(unit_pulse, a, b)
    reversed_outlet, inner_ba = route(unit_pulse, b, a)
    response = [impulse_response(a, b, t) for t in range(len(unit_pulse))]
    assert outlet == reversed_outlet == response
    assert outlet[0] == Fraction(1, 8)
    assert (inner_ab[0], inner_ba[0]) == (a, b)

    synthetic_storm = (
        Fraction(1, 3), 0, Fraction(4, 3), Fraction(2, 5), 0, 2, 0, 0
    )
    storm_ab, _ = route(synthetic_storm, a, b)
    storm_ba, _ = route(synthetic_storm, b, a)
    convolution = [
        sum(synthetic_storm[i] * response[t - i] for i in range(t + 1))
        for t in range(len(synthetic_storm))
    ]
    assert storm_ab == storm_ba == convolution
    print("Outlet response to a unit pulse:", ", ".join(map(str, outlet[:4])))
    print(f"First internal flows: a then b = {inner_ab[0]}, b then a = {inner_ba[0]}")
    print("Both rate orders conserve mass and agree on the synthetic storm's outlet.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_references()
    check_counterexample()


if __name__ == "__main__":
    main()

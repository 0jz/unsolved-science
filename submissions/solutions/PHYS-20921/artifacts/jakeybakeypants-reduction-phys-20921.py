#!/usr/bin/env python3
"""Check a rational stochastic delay LMI with nonintegrable fading noise."""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen


REFERENCES = {
    "10.3934/math.20241560": "about one unsolved problem in asymptotic",
    "10.3934/dcdsb.2020077": "stability of delay differential equations with fading",
}


def check_references():
    for doi, expected in REFERENCES.items():
        doi_url = f"https://doi.org/{doi}"
        request = Request(
            f"https://api.openalex.org/works/{doi_url}",
            headers={"User-Agent": "UnsolvedScience-PHYS-20921/1.0"},
        )
        with urlopen(request, timeout=20) as response:
            record = json.load(response)
        title = record["title"]
        if record["doi"].casefold() != doi_url or not title.casefold().startswith(expected):
            raise ValueError(f"Unexpected OpenAlex record for {doi}: {title}")
        print(f"OpenAlex {doi}: {title}")


def check_certificate():
    a = ((Fraction(-2), Fraction(1, 4)), (Fraction(0), -Fraction(3, 2)))
    b = ((Fraction(1, 2), Fraction(0)), (Fraction(1, 4), Fraction(1, 4)))
    decay = Fraction(1, 2)
    delay = 1
    # For P=R=I, check the upper matrix bound with bottom-right block
    # -(1-decay*delay)I. Convexity gives exp(-decay*delay)>=1-decay*delay.
    lower_magnitude = 1 - decay * delay
    assert lower_magnitude > 0
    complement = tuple(
        tuple(
            a[i][j] + a[j][i] + (1 + decay) * (i == j)
            + sum(x * y for x, y in zip(b[i], b[j])) / lower_magnitude
            for j in range(2)
        )
        for i in range(2)
    )
    assert complement == ((-2, Fraction(1, 2)), (Fraction(1, 2), -Fraction(5, 4)))
    determinant = complement[0][0] * complement[1][1] - complement[0][1]**2
    assert complement[0][0] < 0 and determinant == Fraction(9, 4) > 0

    # With rho=1/(1+t), each interval [2^j-1,2^(j+1)-1] has integral
    # at least 1/2 by its length times the minimum rho on that interval.
    for j in range(8):
        start, end = 2**j - 1, 2 ** (j + 1) - 1
        assert Fraction(end - start, end + 1) == Fraction(1, 2)
    # Integrating rho gives log(1+t), yielding (1+t)exp(-t/2). The
    # inequality exp(t/4)>=1+t/4 gives (1+t)exp(-t/2)<=4exp(-t/4).
    prefactor = 4
    rate = decay - Fraction(1, 4)
    assert prefactor >= 1 and prefactor * (decay - rate) == 1
    print(f"Rational Schur complement determinant: {determinant}.")
    print("Nonintegrable noise rho(t)=1/(1+t) has vanishing time average.")
    print(f"Moment bound: E||x(t)||^2 <= {prefactor}*E[V(0)]*exp(-{rate}*t).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_references()
    check_certificate()


if __name__ == "__main__":
    main()

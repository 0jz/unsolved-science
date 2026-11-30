#!/usr/bin/env python3
"""Verify a phase ambiguity using exactly unitary rational partial waves."""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen


DOI_URL = "https://doi.org/10.15407/ujpe64.8.725"


def check_reference():
    request = Request(
        f"https://api.openalex.org/works/{DOI_URL}",
        headers={"User-Agent": "UnsolvedScience-PHYS-21344/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        record = json.load(response)
    title = record["title"]
    if record["doi"].casefold() != DOI_URL or not title.casefold().startswith(
        "models of elastic pp scattering"
    ):
        raise ValueError(f"Unexpected OpenAlex record: {title}")
    print(f"OpenAlex {DOI_URL}: {title}")


def partial_wave(parameter):
    # a = parameter/(1-i*parameter) gives S=1+2*i*a with unit modulus.
    denominator = 1 + parameter**2
    real, imag = parameter / denominator, parameter**2 / denominator
    assert real**2 + imag**2 == imag
    assert (1 - 2 * imag) ** 2 + (2 * real) ** 2 == 1
    return real, imag


def intensity(real, imag):
    return real**2 + imag**2


def amplitude(waves, cosine):
    legendre_two = (3 * cosine**2 - 1) / 2
    return tuple(w0 + 5 * legendre_two * w2 for w0, w2 in zip(*waves))


def check_counterexample():
    parameters = Fraction(1, 2), Fraction(1)
    model = tuple(partial_wave(value) for value in parameters)
    partner = tuple(partial_wave(-value) for value in parameters)
    # The Legendre basis is real for real cosine, so this relation on each
    # coefficient gives F_partner = -conj(F_model) at all scattering angles.
    assert partner == tuple((-real, imag) for real, imag in model)
    forward = amplitude(model, Fraction(1))
    opposite = amplitude(partner, Fraction(1))
    assert forward[1] == opposite[1] == Fraction(27, 10)
    assert sum(weight * intensity(*wave) for weight, wave in zip((1, 5), model)) == forward[1]
    assert forward[0] / forward[1] == -opposite[0] / opposite[1] == Fraction(29, 27)

    angle = Fraction(1, 2)
    first, second = amplitude(model, angle), amplitude(partner, angle)
    assert intensity(*first) == intensity(*second)
    reference = Fraction(1, 5)
    difference = intensity(first[0] + reference, first[1]) - intensity(
        second[0] + reference, second[1]
    )
    assert difference == 4 * reference * first[0] == Fraction(7, 100)
    print("Identical angular intensity and forward imaginary amplitude.")
    print(f"Forward real-to-imaginary ratios: {forward[0]/forward[1]}, {opposite[0]/opposite[1]}.")
    print(f"Illustrative reference-wave intensity difference at cos(theta)=1/2: {difference}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_reference()
    check_counterexample()


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact counterexamples to the linear stability-in-probability hypothesis.

For any nonzero initial value, the scalar recursion is the initial value
times the product of its independent multipliers. In the symmetric two-point
example the absolute value of every multiplier is at least two, so every
sample path exits any fixed neighborhood of zero regardless of how small the
nonzero initial value is. The exit probability is one.

The uniform-noise example uses Remark 1 of the source. Its multiplier Y has
law Uniform[2-b,2+b] with b=4*sqrt(3)>6, so the support contains [-2,2].
The contribution of |Y|<1 to the mean log multiplier is -1/b, since
the integral of log(y) from zero to one is -1. The contribution from
1<=|Y|<2 is nonnegative. The remaining mass is 1-2/b and contributes at
least (1-2/b)*log(2). Since log(2)>1/2 by integrating 1/t on [1,2],
the mean log multiplier is >1/2-2/b>1/6. The log is integrable because
the singularity is integrable and the support is bounded. The strong law
therefore gives almost-sure exponential growth and exit probability one.

For contrast, the skew two-point example has the same mean and variance
but negative mean log multiplier. By the strong law the product tends to
zero and its pathwise supremum is finite almost surely. Multiplying this
supremum by an initial value tending to zero gives stability in probability.
"""

import argparse
from fractions import Fraction
import json
import re
from urllib.request import Request, urlopen


REFERENCES = {
    "10.3390/math12010110": "About an Unsolved Problem of Stabilization by Noise",
    "10.3390/axioms14060452": "About Some Unsolved Problems in the Stability Theory",
}
A = Fraction(2)
SIGMA = Fraction(4)


def normalize(title):
    return " ".join(re.findall(r"[a-z0-9]+", title.casefold()))


def check_references():
    for doi, expected_title in REFERENCES.items():
        request = Request(
            f"https://api.crossref.org/works/{doi}",
            headers={"User-Agent": "UnsolvedScience-PHYS-20878/1.0"},
        )
        with urlopen(request, timeout=20) as response:
            record = json.load(response)["message"]
        title = record["title"][0]
        if record["DOI"].casefold() != doi or not normalize(title).startswith(
            normalize(expected_title)
        ):
            raise ValueError(f"Unexpected Crossref record for {doi}: {title}")
        print(f"Crossref {doi}: {title}")


def check_noise_law(law):
    assert sum(probability for _, probability in law) == 1
    assert all(probability > 0 for _, probability in law)
    assert sum(value * probability for value, probability in law) == 0
    assert sum(value**2 * probability for value, probability in law) == 1


def check_counterexamples():
    assert 0 < 2 * (A - 1) < SIGMA**2
    symmetric = ((-1, Fraction(1, 2)), (1, Fraction(1, 2)))
    check_noise_law(symmetric)
    multipliers = tuple(A + SIGMA * value for value, _ in symmetric)
    assert multipliers == (-2, 6)
    expansion = min(map(abs, multipliers))
    assert expansion == 2
    print(f"Eq. (12): 0 < {2 * (A - 1)} < {SIGMA**2}")
    print(f"Symmetric noise multipliers: {multipliers[0]}, {multipliers[1]}. "
          f"Pathwise expansion >= {expansion}.")

    # Uniform [-1,1] has variance 1/3. Multiplying by sqrt(3) gives
    # unit variance. In Y the half-width is SIGMA*sqrt(3).
    half_width_squared = 3 * SIGMA**2
    width_lower = Fraction(6)
    assert half_width_squared > width_lower**2
    assert width_lower >= A + 2
    drift_lower = Fraction(1, 2) - 2 / width_lower
    assert drift_lower == Fraction(1, 6) > 0
    print(f"Uniform noise: mean log multiplier > {drift_lower}.")

    skew = ((-Fraction(3, 8), Fraction(64, 73)), (Fraction(8, 3), Fraction(9, 73)))
    check_noise_law(skew)
    lower, upper = (A + SIGMA * value for value, _ in skew)
    assert (lower, upper) == (Fraction(1, 2), Fraction(38, 3))
    # The 73rd power clears the denominators of the two probability weights.
    assert lower**64 * upper**9 < 1
    print("Skew noise with the same first two moments: mean log multiplier < 0.")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_references()
    check_counterexamples()


if __name__ == "__main__":
    main()

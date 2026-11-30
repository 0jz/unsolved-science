"""Exact regression for the activity-quantifier ambiguity in FORM-22097.

On K_{1,3}, the diagonal polynomial is p(z)=(1+z)^3+z.
Writing y=1+z gives y^3+y-1. This polynomial is strictly
increasing on the real axis (derivative 3*y^2+1) and changes
sign between 0 and 3/4. Its other two roots are conjugate and
have real part -y_real/2, by Vieta. Thus all roots of p have
real part strictly less than -1/4. The same graph has a
multivariate zero with every activity in Re(z)>-1/4.

This is one regression fixture for confusing diagonal and
independent activities. The universal claims are proved in
Peters and Regts, arXiv:1701.08049v3.
"""
import argparse
from fractions import Fraction
from itertools import combinations
import json
from urllib.error import URLError
from urllib.request import urlopen


DOI = "10.1307/mmj/1541667626"
TITLE = "on a conjecture of sokal concerning roots of the independence polynomial"


def check_crossref():
    with urlopen("https://api.crossref.org/works/" + DOI, timeout=15) as response:
        work = json.load(response)["message"]
    authors = [author["family"] for author in work["author"]]
    if (work["DOI"].lower(), work["title"][0].casefold(), authors) != (
        DOI, TITLE, ["Peters", "Regts"]
    ):
        raise ValueError("Crossref record did not match the expected publication")
    print(f"Crossref confirmed {DOI} (Peters and Regts)")


def multiply(a, b):
    real_a, imag_a = a
    real_b, imag_b = b
    return real_a * real_b - imag_a * imag_b, real_a * imag_b + imag_a * real_b


def check_fixture():
    vertices = range(4)
    edges = [(0, 1), (0, 2), (0, 3)]
    degree = max(sum(v in edge for edge in edges) for v in vertices)
    endpoint = Fraction((degree - 1) ** (degree - 1), (degree - 2) ** degree)
    weights = [(2, -2), (0, 1), (0, 1), (0, 1)]
    coefficients = [0] * 5
    real_part = imaginary_part = 0
    for size in range(5):
        for subset in combinations(vertices, size):
            if any(u in subset and v in subset for u, v in edges):
                continue
            coefficients[size] += 1
            term = (1, 0)
            for vertex in subset:
                term = multiply(term, weights[vertex])
            real_part += term[0]
            imaginary_part += term[1]

    if (degree, endpoint, coefficients) != (3, 4, [1, 4, 3, 1, 0]):
        raise ValueError("Unexpected graph data or diagonal polynomial")
    # These coefficients give p(y-1) = y^3+y-1.
    upper = Fraction(3, 4)
    upper_value = upper**3 + upper - 1
    if upper_value != Fraction(11, 64):
        raise ValueError("Unexpected upper sign for the real-root bracket")
    if any(4 * re <= -1 for re, _ in weights):
        raise ValueError("A weight is outside the proposed half-plane")
    if (real_part, imaginary_part) != (0, 0):
        raise ValueError("The supplied activity vector is not a zero")

    print(f"Maximum degree {degree}, threshold {endpoint}, p(z)=1+4z+3z^2+z^3")
    print(f"Shifted cubic signs: q(0)=-1, q(3/4)={upper_value}")
    print("All diagonal roots satisfy Re(z)<-1/4 by monotonicity and Vieta.")
    print("All entrywise activities lie in Re(z)>-1/4 and Z(2-2i,i,i,i)=0.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact fixture only")
    args = parser.parse_args()
    check_fixture()
    if not args.offline:
        try:
            check_crossref()
        except (URLError, TimeoutError, KeyError, IndexError, ValueError) as error:
            parser.exit(1, f"Live Crossref check failed: {error}\n")


if __name__ == "__main__":
    main()

"""Verify the Problem 37 counterexample with exact integers and rationals."""

from fractions import Fraction
from math import comb, factorial, prod


def main() -> None:
    root_degree = 47
    factorial_scale = factorial(root_degree)
    root = [
        (-1) ** i * comb(root_degree + 1, i + 1) * (factorial_scale // factorial(i))
        for i in range(root_degree + 1)
    ]
    square = [0] * (2 * root_degree + 1)
    for i, left in enumerate(root):
        for j, right in enumerate(root):
            square[i + j] += left * right

    diagonal = [k * k + k + 1 for k in range(len(square))]
    denominator = prod(diagonal)
    source = [
        coefficient * factorial(k) * (denominator // diagonal[k])
        for k, coefficient in enumerate(square)
    ]
    correction = -sum(source)
    image = [denominator * coefficient for coefficient in square]
    source[0] += correction
    image[0] += correction

    if denominator <= 0 or correction <= 0:
        raise ValueError("The image is not certified strictly positive on the real line")
    if sum(source) != 0:
        raise ValueError("The source does not vanish at one")
    if not all(
        coefficient * diagonal[k] == image[k] * factorial(k)
        for k, coefficient in enumerate(source)
    ):
        raise ValueError("The coefficient substitution failed")
    if len(source) != 95 or len(image) != 95 or source[-1] <= 0 or image[-1] <= 0:
        raise ValueError("The source and image must both have degree 94")

    # Independently recompute the inverse-transform square value.
    moment = sum(
        Fraction(
            (-1) ** (i + j)
            * comb(root_degree + 1, i + 1)
            * comb(root_degree + 1, j + 1)
            * comb(i + j, i),
            diagonal[i + j],
        )
        for i in range(root_degree + 1)
        for j in range(root_degree + 1)
    )
    if moment != -Fraction(correction, denominator * factorial_scale**2) or not -4 < moment < -3:
        raise ValueError("The independently computed squared moment disagrees")

    print("[PASS] 95 coefficient identities, input root at 1, positive image, both degrees 94")


if __name__ == "__main__":
    main()

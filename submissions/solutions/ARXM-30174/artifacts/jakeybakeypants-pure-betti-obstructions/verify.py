"""Exact integer certificate for Erman–Sam Questions 6.1 and 6.2."""

from math import comb, gcd


def require(condition, description):
    if not condition:
        raise SystemExit(f"[FAIL] {description}")


def numerator(degrees, ranks, dimension):
    require(len(degrees) == len(ranks) == dimension + 1, "table shape")
    require(degrees[0] == 0, "initial degree")
    require(all(a < b for a, b in zip(degrees, degrees[1:])), "strict degrees")
    require(all(rank > 0 for rank in ranks), "positive integral ranks")
    require(gcd(*ranks) == 1, "primitive ranks")
    require(ranks[:2] == (1, 2), "one generator and two relations")
    coefficients = [0] * (degrees[-1] + 1)
    for index, (degree, rank) in enumerate(zip(degrees, ranks)):
        coefficients[degree] = (-1) ** index * rank
    for power in range(dimension):
        moment = sum(c * d**power for d, c in enumerate(coefficients))
        require(moment == 0, f"Herzog–Kühl equation {power}")
    return coefficients


def main():
    cubic = numerator((0, 6, 20, 21), (1, 2, 9, 8), 3)
    require(sum(c * (-1)**d for d, c in enumerate(cubic)) == 16,
            "Question 6.1 Heisenberg numerator at -1")

    quartic = numerator((0, 1, 4, 5, 6), (1, 2, 5, 6, 2), 4)
    quotient = (1, 2, 2)
    reconstructed = [0] * len(quartic)
    for degree in range(5):
        for shift, coefficient in enumerate(quotient):
            reconstructed[degree + shift] += (-1)**degree * comb(4, degree) * coefficient
    require(reconstructed == quartic, "Question 6.2 numerator factorization")
    require(sum(c * (-1)**d for d, c in enumerate(quotient)) == 1,
            "Question 6.2 reduced numerator at -1")
    print("[PASS] Both pure tables and their exact Hilbert-series obstructions")


if __name__ == "__main__":
    main()

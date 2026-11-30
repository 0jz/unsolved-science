"""Exact finite arithmetic for the one-term Chebyshev separation."""
from fractions import Fraction
from itertools import combinations

TAIL_WEIGHTS = (Fraction(0), Fraction(1, 6), Fraction(1, 3))
TARGET = (Fraction(101, 100), Fraction(1), Fraction(1, 5))
ALTERNATIVE = (TARGET[0], TARGET[1] - Fraction(7, 5), TARGET[2])


def contribution(vector, indices):
    size = len(indices)
    selected = sum(abs(vector[i]) for i in indices)
    tail = sum(weight * value for i, (weight, value) in enumerate(zip(TAIL_WEIGHTS, vector))
               if i not in indices)
    return Fraction(size + 2, 3 * size) * selected + abs(tail)


def main():
    assert abs(TARGET[0]) > max(map(abs, TARGET[1:]))
    assert TAIL_WEIGHTS[0] == 0
    greedy_lower_bound = contribution(TARGET, (1,))
    assert greedy_lower_bound == Fraction(16, 15)

    assert sum(weight * value for weight, value in zip(TAIL_WEIGHTS, ALTERNATIVE)) == 0
    contributions = [
        contribution(ALTERNATIVE, indices)
        for size in (1, 2, 3)
        for indices in combinations(range(3), size)
    ]
    assert contributions == [
        Fraction(101, 100), Fraction(7, 15), Fraction(4, 15),
        Fraction(151, 150), Fraction(131, 150), Fraction(2, 5), Fraction(161, 180),
    ]
    assert max(contributions) == Fraction(101, 100) < greedy_lower_bound
    print(f"Chebyshev greedy error is at least {greedy_lower_bound}; "
          f"an alternative one-term residual has norm {max(contributions)}.")


if __name__ == "__main__":
    main()

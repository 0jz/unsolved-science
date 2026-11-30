"""Check the two-server counterexample on exact irrational-rotation trajectories."""

from dataclasses import dataclass
from fractions import Fraction
from functools import total_ordering
from math import isqrt


@total_ordering
@dataclass(frozen=True)
class Quadratic:
    """Represent p + q sqrt(2), with exact rational coefficients."""

    p: Fraction
    q: Fraction = Fraction(0)

    def __add__(self, other: "Quadratic") -> "Quadratic":
        return Quadratic(self.p + other.p, self.q + other.q)

    def __sub__(self, other: "Quadratic") -> "Quadratic":
        return Quadratic(self.p - other.p, self.q - other.q)

    def __lt__(self, other: "Quadratic") -> bool:
        difference = self - other
        p, q = difference.p, difference.q
        if q >= 0:
            return p < 0 and p * p > 2 * q * q
        return p <= 0 or p * p < 2 * q * q


ZERO, ONE, TWO, THREE = (Quadratic(Fraction(i)) for i in range(4))
Workload = tuple[Quadratic, Quadratic]


def parameter(index: int) -> Quadratic:
    """Return (1 + {index sqrt(2)}) / 2 for a nonnegative index."""
    floor = isqrt(2 * index * index)
    return Quadratic(Fraction(1 - floor, 2), Fraction(index, 2))


def update(w: Workload, service: Quadratic, time: Quadratic) -> Workload:
    first = max(ZERO, w[0] + service - time)
    second = max(ZERO, w[1] - time)
    return min(first, second), max(first, second)


def verify_blocks(count: int) -> None:
    for index in range(count):
        a = parameter(index)
        assert ZERO < a < ONE
        service_a, service_b = a + TWO, a + THREE
        assert (a + a + THREE + THREE) - (service_a + service_b) == ONE
        for b in (ZERO, Quadratic(Fraction(1, 2)), a, ONE):
            middle = update((ZERO, b), service_a, a)
            assert middle == (max(ZERO, b - a), TWO)
            assert update(middle, service_b, THREE) == (ZERO, max(a, b))
    print(f"PASS {count} irrational-rotation blocks: exact workload map and slack +1")


def verify_trajectory(phase_b: bool, horizon: int) -> None:
    w = (ZERO, ZERO)
    index = 0
    initial_phase = "B" if phase_b else "A"
    event = (ZERO, ONE)
    stationary_hits = 0
    for _ in range(horizon):
        a = parameter(index)
        stationary = (ONE - a, TWO) if phase_b else event
        stationary_hits += stationary == event
        assert w != event
        service, time = (a + THREE, THREE) if phase_b else (a + TWO, a)
        w = update(w, service, time)
        if phase_b:
            index += 1
        phase_b = not phase_b
        next_stationary = (ONE - parameter(index), TWO) if phase_b else event
        assert update(stationary, service, time) == next_stationary
    assert 2 * stationary_hits == horizon
    assert w != event
    print(f"PASS phase {initial_phase} start: {horizon} transient checks, "
          f"0 hits; stationary path {stationary_hits} hits")


if __name__ == "__main__":
    verify_blocks(2048)
    verify_trajectory(False, 4096)
    verify_trajectory(True, 4096)

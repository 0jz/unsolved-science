"""Rational finite-horizon enclosures for residual-state SRPT. Python 3.10+."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from math import ceil, comb, factorial


def sorted_state(values):
    return tuple(sorted((x for x in values if x > 0), reverse=True))


@lru_cache(None)
def flow(state, servers, duration):
    """Run the batch SRPT schedule until duration elapses."""
    ready = [Q(0)] * servers
    residuals = []
    for size in reversed(state):
        i = min(range(servers), key=ready.__getitem__)
        start = ready[i]
        ready[i] = start + size
        residuals.append(size - min(size, max(Q(0), duration - start)))
    return sorted_state(residuals)


def mark_outcomes(law, count):
    """Integrate the unordered iid service marks in one occupied cell."""
    for indices in combinations_with_replacement(range(len(law)), count):
        multiplicities = [indices.count(i) for i in range(len(law))]
        permutation_count = factorial(count)
        probability = Q(1)
        for (_, mass), m in zip(law, multiplicities):
            permutation_count //= factorial(m)
            probability *= mass ** m
        yield tuple(law[i][0] for i in indices), permutation_count * probability


def count_bounds(k, law, horizon, cells, arrivals):
    """Return conditional mean-number lower/upper bounds given exactly j arrivals."""
    if min(k, cells) < 1 or horizon <= 0 or arrivals < 0:
        raise ValueError("invalid configuration")
    if any(x < 0 or p <= 0 for x, p in law) or sum(p for _, p in law) != 1:
        raise ValueError("invalid service law")
    width = Q(horizon, cells)
    outcomes = [list(mark_outcomes(law, i)) for i in range(arrivals + 1)]
    states = {(arrivals, (), ()): Q(1)}
    for remaining_cells in range(cells, 0, -1):
        next_states = defaultdict(Q)
        success = Q(1, remaining_cells)
        for (remaining, lower, upper), mass in states.items():
            for batch in range(remaining + 1):
                p = comb(remaining, batch) * success**batch * (1-success)**(remaining-batch)
                if not p:
                    continue
                for marks, mark_mass in outcomes[batch]:
                    if batch:
                        lo = sorted_state(x - width for x in lower + marks)
                        hi = sorted_state(upper + marks)
                    else:
                        lo = flow(lower, k, width)
                        hi = flow(upper, k, width)
                    assert len(lo) <= len(hi) and all(a <= b for a, b in zip(lo, hi))
                    next_states[remaining - batch, lo, hi] += mass * p * mark_mass
        states = next_states
    assert sum(states.values()) == 1 and all(left == 0 for left, _, _ in states)
    return tuple(sum(mass * len(key[i]) for key, mass in states.items()) for i in (1, 2))


def exp_neg_bounds(z, terms):
    """Rational bounds on exp(-z) obtained by inverting positive Taylor sums."""
    if z < 0 or z >= terms + 2:
        raise ValueError("choose a longer series")
    known = sum(z**i / factorial(i) for i in range(terms + 1))
    remainder = z**(terms + 1) / factorial(terms + 1) / (1 - z / (terms + 2))
    return 1 / (known + remainder), 1 / known


def poisson_bounds(z, coefficients):
    """Incorporate j=0,...,J coefficient intervals and the entire tail."""
    j_max = len(coefficients) - 1
    if z >= j_max + 1:
        raise ValueError("need more coefficients for the geometric tail bound")
    lo_exp, hi_exp = exp_neg_bounds(z, max(j_max, 20))
    lo = sum(z**j / factorial(j) * interval[0] for j, interval in enumerate(coefficients))
    hi = sum(z**j / factorial(j) * interval[1] for j, interval in enumerate(coefficients))
    tail = z * z**j_max / factorial(j_max) / (1 - z / (j_max + 1))
    return lo_exp * lo, hi_exp * (hi + tail)


def stationary_error_parameters(k, arrival_rate, law, tolerance):
    """Produce an exact symbolic horizon for a rational bounded-support law.

    At H=(2*n*M*repeats)*2**exponent the proven mean-number
    enclosure has width at most tolerance, before finite-integral quadrature.
    Keeping the exponent symbolic avoids constructing an unusably large H.
    """
    mean, second, third = (
        sum(mass * size**r for size, mass in law) for r in (1, 2, 3)
    )
    rate = Q(arrival_rate)
    d = k - rate * mean
    if d <= 0 or rate <= 0 or tolerance <= 0:
        raise ValueError("requires stable positive load and tolerance")
    maximum = max(size for size, _ in law)
    if maximum == 0:
        raise ValueError("positive service mean required")
    v, w = rate * second, rate * third
    expected_q = v / (2*d)
    expected_q2 = v*v / (2*d*d) + w / (3*d)
    offset = 2*k*maximum
    expected_z = offset + expected_q
    expected_z2 = offset**2 + 2*offset*expected_q + expected_q2
    moment = expected_z2 / d**2 + v*expected_z / d**3
    c = 2*k / d + rate*mean / (2*d*d)
    lookback = max(1, ceil(2*rate*moment / tolerance))
    recent_second = (rate*lookback)**2 + rate*lookback
    delta_goal = min(Q(1), tolerance**2 / (4*recent_second))
    n = max(1, ceil(4*rate*c*mean / delta_goal))
    p_bound = rate*c*mean / n
    exponent = ceil(2*rate*n*maximum)
    repeats = ceil(2 / delta_goal)

    # exp(-z) >= 2**(-ceil(2z)), since exp(1)<4. For
    # J/2 = repeats*2**exponent, (1-q)**(J/2) <= 1/(1+repeats).
    assert exponent >= 2*rate*n*maximum
    delta_bound = 2*p_bound + Q(1, 1 + repeats)
    assert recent_second*delta_bound <= tolerance**2/4
    assert rate*moment/lookback <= tolerance/2
    return 2*n*maximum*repeats, exponent


def main():
    k, horizon = 2, Q(2)
    law = ((Q(1), Q(1)),)
    # For j<=k all start at their arrival, giving j/2. For j=k+1
    # there is one extra survivor precisely when all epochs are in (0,1].
    exact = [Q(0), Q(1, 2), Q(1), Q(13, 8)]
    previous = [(Q(0), Q(j)) for j in range(4)]
    for grid in (2, 4, 8, 16):
        current = [count_bounds(k, law, horizon, grid, j) for j in range(4)]
        for (a, b), (lo, hi), value in zip(previous, current, exact):
            assert a <= lo <= value <= hi <= b
        previous = current
        print(f"cells={grid}  b3 in [{current[3][0]}, {current[3][1]}], exact=13/8")
    lo, hi = poisson_bounds(Q(1, 2), previous)
    assert 0 < lo < hi < 1
    print(f"empty-start mean N at H=2, lambda=1/4 in [{lo}, {hi}]")

    # A two-point law admits preemption: the unit tag interrupts a
    # previous size-3 job on one server. Compare with the exact sample path.
    state = flow((Q(3),), 1, Q(1, 2))
    state = sorted_state(state + (Q(1),))
    assert flow(state, 1, Q(1)) == (Q(5, 2),)
    two_point = ((Q(1), Q(1, 2)), (Q(3), Q(1, 2)))
    fine = count_bounds(1, two_point, Q(2), 8, 2)
    coarse = count_bounds(1, two_point, Q(2), 4, 2)
    assert coarse[0] <= fine[0] <= fine[1] <= coarse[1]
    print(f"two-point preemptive case b2 in [{fine[0]}, {fine[1]}]")
    multiplier, exponent = stationary_error_parameters(2, Q(3, 4), two_point, Q(1, 100))
    print(f"rho=3/4, stationary mean-number error <= 1/100 at H={multiplier}*2^{exponent}")


if __name__ == "__main__":
    main()

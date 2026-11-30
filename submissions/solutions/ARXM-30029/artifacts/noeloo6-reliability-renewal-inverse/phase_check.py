"""Independent exact comparison with a four-state continuous-time Markov chain."""
from fractions import Fraction as F
from math import comb


def verify(q, injection, order=40):
    # For unit-rate two-stage Erlang lifetimes and failure probability q,
    # the renewal series gives the derivatives at zero of e^t times each mass.
    tilted_up, tilted_repair = [], []
    for j in range(order + 1):
        cycles, phase = divmod(j, 4)
        tilted_up.append(injection * q ** cycles if phase < 2 else 0)
        tilted_repair.append(injection * q ** (cycles + 1) if phase >= 2 else 0)

    # An independent generator for (up1, up2, repair1, repair2). The completion
    # transition of rate 1-q leaves the transient state space.
    state = [injection, 0, 0, 0]
    for j in range(order + 1):
        for series, actual in ((tilted_up, sum(state[:2])), (tilted_repair, sum(state[2:]))):
            derivative = sum((-1) ** (j-i) * comb(j, i) * series[i] for i in range(j+1))
            assert derivative == actual, (q, injection, j, derivative, actual)
        up1, up2, rep1, rep2 = state
        state = [-up1 + rep2, up1 - up2, q * up2 - rep1, rep1 - rep2]


def main():
    for q in (F(1, 16), F(1, 3), F(7, 8)):
        for injection in (1, 2):
            verify(q, injection)
    print("492 exact derivatives match an independent four-phase generator.")


if __name__ == "__main__":
    main()

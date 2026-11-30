"""Certify an additive-optimal memoryless policy for a rational common-reset POMDP."""
from fractions import Fraction as Q
from itertools import product
from math import ceil
import json
import sys


def dot(weights, values):
    return sum(w*v for w, v in zip(weights, values, strict=True))


def probability_row(row, width):
    row = tuple(Q(x) for x in row)
    if len(row) != width or min(row) < 0 or sum(row) != 1:
        raise ValueError("invalid probability row")
    return row


def simplex_counts(total, parts):
    if parts == 1:
        yield (total,)
    else:
        for i in range(total+1):
            for tail in simplex_counts(total-i, parts-1):
                yield (i,) + tail


def plan(transitions, observations, rewards, epsilon):
    """Arrays are P[state][action][next], O[state][observation], r[state][action]."""
    eps = Q(epsilon)
    if not 0 < eps <= 1:
        raise ValueError("epsilon must be in (0,1]")
    states = len(transitions)
    actions = len(transitions[0])
    symbols = len(observations[0])
    P = [[probability_row(row, states) for row in state] for state in transitions]
    O = [probability_row(row, symbols) for row in observations]
    R = [tuple(Q(x) for x in row) for row in rewards]
    if (len(O) != states or len(R) != states or any(len(s) != actions for s in P)
            or any(len(s) != actions or not all(0 <= v <= 1 for v in s) for s in R)):
        raise ValueError("inconsistent dimensions or reward outside [0,1]")

    reset = [min(row[t] for state in P for row in state) for t in range(states)]
    kappa = sum(reset)
    if kappa == 0:
        raise ValueError("this guarantee requires a positive common reset mass")
    kernel = [[[p-base for p, base in zip(row, reset)] for row in state] for state in P]
    support = [[s for s in range(states) if O[s][y]] for y in range(symbols)]
    shared = [y for y in range(symbols) if len(support[y]) > 1]
    alpha_row = [sum(row[y] for y in shared) for row in O]
    alpha = max(alpha_row)
    denom = max(1, ceil(2*alpha*(actions-1)/(kappa*eps)))
    grid_error = alpha*(actions-1)/(kappa*denom)
    horizon, truncation = 1, 1-kappa
    while truncation > eps/2:
        truncation *= 1-kappa
        horizon += 1
    # When there is no ambiguous observation the grid is unnecessary.
    grid = [tuple(Q(i, denom) for i in counts)
            for counts in simplex_counts(denom, actions)] if shared else []
    best, best_policy = None, None
    for fixed in product(grid, repeat=len(shared)):
        v = [Q(0)]*states
        for _ in range(horizon):
            new_values, greedy = [], []
            for s in range(states):
                q = [r+dot(row, v) for r, row in zip(R[s], kernel[s])]
                choice = max(range(actions), key=q.__getitem__)
                ambiguous = sum(O[s][y]*dot(policy, q) for y, policy in zip(shared, fixed))
                new_values.append(ambiguous+(1-alpha_row[s])*q[choice])
                greedy.append(choice)
            v = new_values
        lower = dot(reset, v)
        if best is None or lower > best:
            best = lower
            best_policy = dict(zip(shared, fixed))
            for y, sources in enumerate(support):
                if y not in best_policy:
                    a = greedy[sources[0]] if sources else 0
                    best_policy[y] = tuple(Q(j == a) for j in range(actions))
    return {
        "policy": [list(map(str, best_policy[y])) for y in range(symbols)],
        "lower": str(best), "upper": str(min(Q(1), best+grid_error+truncation)),
        "reset_mass": str(kappa), "grid_denominator": denom, "horizon": horizon,
    }


if __name__ == "__main__":
    with open(sys.argv[1]) as stream:
        model = json.load(stream, parse_float=Q)
    print(json.dumps(plan(**model), indent=2))

#!/usr/bin/env python3
"""Exact diagnostic witnesses for the underspecified PHYS-20807 catalog entry.

These elementary finite examples are audit evidence, not a solution of a
general statistical-mechanics problem. Standard library only; no floating point.
"""

from fractions import Fraction as F
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def poly(values):
    values = [F(x) for x in values]
    while len(values) > 1 and values[-1] == 0:
        values.pop()
    return tuple(values)


def add(a, b):
    return poly([
        (a[i] if i < len(a) else F(0))
        + (b[i] if i < len(b) else F(0))
        for i in range(max(len(a), len(b)))
    ])


def mul(a, b):
    result = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return poly(result)


def summands(items):
    result = poly([0])
    for item in items:
        result = add(result, item)
    return result


def evaluate(a, x):
    return sum((value * x**power for power, value in enumerate(a)), F(0))


def rational_matrix_product(vector, matrix):
    return [sum((vector[i] * matrix[i][j] for i in range(len(vector))), F(0))
            for j in range(len(matrix))]


def fractions_as_strings(values):
    return [str(x) for x in values]


def witness_switching():
    # Row-vector convention: stationary pi solves pi Q = 0.
    # Q coefficients are polynomials in epsilon, in increasing degree order.
    zero, one, eps = poly([0]), poly([1]), poly([0, 1])
    Q = [
        [poly([-1, -1]), one, eps, zero],
        [poly([2]), poly([-2, -1]), zero, eps],
        [eps, zero, poly([-1, -1]), one],
        [zero, eps, poly([4]), poly([-4, -1])],
    ]
    denominator = poly([30, 16])
    numerators = [poly([10, 6]), poly([5, 2]), poly([12, 6]), poly([3, 2])]
    require(all(summands(row) == zero for row in Q), "generator row sum")
    require(summands(numerators) == denominator, "normalization identity")
    half_denominator = mul(poly([F(1, 2)]), denominator)
    require(add(numerators[0], numerators[1]) == half_denominator
            == add(numerators[2], numerators[3]), "environment marginal identity")
    require(all(summands(mul(numerators[i], Q[i][j]) for i in range(4)) == zero
                for j in range(4)), "stationarity polynomial identity")
    for row in range(4):
        for col in range(4):
            if row != col:
                require(all(c >= 0 for c in Q[row][col]), "off-diagonal sign")
    # Every coefficient of every stationary numerator and denominator is positive.
    require(all(c > 0 for p in [denominator, *numerators] for c in p), "positive mass")
    # For epsilon > 0, a nonzero off-diagonal polynomial here is a positive edge.
    for start in range(4):
        reached = {start}
        while True:
            nxt = reached | {j for i in reached for j in range(4)
                             if i != j and Q[i][j] != zero}
            if nxt == reached:
                break
            reached = nxt
        require(len(reached) == 4, "irreducibility graph")
    frozen = [(F(2, 3), F(1, 3)), (F(4, 5), F(1, 5))]
    require(frozen[0][0] * 1 == frozen[0][1] * 2, "a detailed balance")
    require(frozen[1][0] * 1 == frozen[1][1] * 4, "b detailed balance")
    mixture = (frozen[0][1] + frozen[1][1]) / 2
    require(mixture == F(4, 15), "slow-mixture value")
    # Difference: p_epsilon(1) - 4/15 = -2 epsilon/[15 (15+8 epsilon)].
    excited_num = add(numerators[1], numerators[3])
    difference_num = add(mul(poly([15]), excited_num), mul(poly([-4]), denominator))
    require(difference_num == poly([0, -4]), "nonzero difference numerator")
    require(evaluate(excited_num, F(0)) / evaluate(denominator, F(0)) == mixture,
            "zero-switching limit value")
    joint_mixture = [F(1, 3), F(1, 6), F(2, 5), F(1, 10)]
    mixture_residual = [summands(mul(poly([joint_mixture[i]]), Q[i][j])
                                for i in range(4)) for j in range(4)]
    require(mixture_residual == [poly([0, F(1, 15)]), poly([0, F(-1, 15)]),
                                 poly([0, F(-1, 15)]), poly([0, F(1, 15)])],
            "joint mixture fails stationarity at positive switching rate")
    Q0 = [[evaluate(p, F(0)) for p in row] for row in Q]
    frozen_a_only = [F(2, 3), F(1, 3), F(0), F(0)]
    frozen_b_only = [F(0), F(0), F(4, 5), F(1, 5)]
    require(rational_matrix_product(frozen_a_only, Q0) == [F(0)] * 4
            and rational_matrix_product(frozen_b_only, Q0) == [F(0)] * 4,
            "zero-switching stationary alternatives")
    pi1 = [evaluate(p, F(1)) / evaluate(denominator, F(1)) for p in numerators]
    Q1 = [[evaluate(p, F(1)) for p in row] for row in Q]
    require(pi1 == [F(8, 23), F(7, 46), F(9, 23), F(5, 46)], "epsilon-one law")
    require(rational_matrix_product(pi1, Q1) == [F(0)] * 4, "epsilon-one residual")
    require(pi1[0] + pi1[1] == F(1, 2) == pi1[2] + pi1[3], "environment marginal")
    require(pi1[1] + pi1[3] == F(6, 23), "excited marginal")
    require(mixture - (pi1[1] + pi1[3]) == F(2, 345), "exact discrepancy")
    return {
        "parameter_domain": "epsilon > 0",
        "state_order": ["a0", "a1", "b0", "b1"],
        "stationarity_polynomial_residual": ["0", "0", "0", "0"],
        "stationary_numerators": [[str(x) for x in p] for p in numerators],
        "stationary_denominator": [str(x) for x in denominator],
        "polynomial_coefficient_order": "constant, epsilon",
        "frozen_excited_probabilities": ["1/3", "1/5"],
        "environment_probabilities": ["1/2", "1/2"],
        "adiabatic_excited_probability": str(mixture),
        "finite_switching_excited_probability": "(4+2*epsilon)/(15+8*epsilon)",
        "finite_minus_adiabatic": "-2*epsilon/(15*(15+8*epsilon))",
        "joint_mixture_stationarity_residual": ["epsilon/15", "-epsilon/15",
                                                   "-epsilon/15", "epsilon/15"],
        "zero_switching_stationary_excited_alternatives": ["1/3", "1/5"],
        "epsilon_one_stationary_distribution": fractions_as_strings(pi1),
        "epsilon_one_excited_probability": "6/23",
        "epsilon_one_marginal_total_variation": "2/345",
    }


def normalize(values):
    total = sum(values, F(0))
    require(total > 0, "normalization denominator")
    return tuple(x / total for x in values)


def weighted_average(weights, values):
    return tuple(sum((weights[j] * values[j][i] for j in range(len(weights))), F(0))
                 for i in range(len(values[0])))


def witness_normalization():
    # E=(0,1), beta=(log 2, log 4); exact exp(-beta E) values are rational.
    raw = [(F(1), F(1, 2)), (F(1), F(1, 4))]
    weights = (F(1, 2), F(1, 2))
    partition = [sum(row, F(0)) for row in raw]
    A = normalize(weighted_average(weights, raw))
    B = weighted_average(weights, [normalize(row) for row in raw])
    require(A == (F(8, 11), F(3, 11)), "type-A probabilities")
    require(B == (F(11, 15), F(4, 15)), "type-B probabilities")
    require(A[1] - B[1] == F(1, 165), "normalization-order discrepancy")
    transformed = normalize([weights[j] / partition[j] for j in range(2)])
    require(transformed == (F(5, 11), F(6, 11)), "transformed mixing weights")
    require(normalize(weighted_average(transformed, raw)) == B, "type-B to type-A identity")
    return {
        "energies": ["0", "1"],
        "inverse_temperatures": ["log(2)", "log(4)"],
        "initial_mixing_weights": fractions_as_strings(weights),
        "partition_functions": fractions_as_strings(partition),
        "type_A": fractions_as_strings(A),
        "type_B": fractions_as_strings(B),
        "excited_probability_difference_A_minus_B": "1/165",
        "reweighted_type_A_weights_equivalent_to_type_B": fractions_as_strings(transformed),
    }


def witness_time_average():
    permutation = [1, 0, 3, 2]
    uniform = [F(1, 4)] * 4
    pushed = [F(0)] * 4
    for x in range(4):
        pushed[permutation[x]] += uniform[x]
    require(pushed == uniform, "invariance")
    A = {0, 1}
    ensemble = sum((uniform[x] for x in A), F(0))
    time_averages = []
    for start in range(4):
        orbit, x = [], start
        while x not in orbit:
            orbit.append(x)
            x = permutation[x]
        require(x == start, "periodic from initial state")
        time_averages.append(F(sum(y in A for y in orbit), len(orbit)))
    require(ensemble == F(1, 2), "ensemble probability")
    require(time_averages == [F(1), F(1), F(0), F(0)], "orbit frequencies")
    require(all(x != ensemble for x in time_averages), "invariance is insufficient")
    return {
        "permutation": permutation,
        "invariant_distribution": fractions_as_strings(uniform),
        "macrostate": [0, 1],
        "ensemble_probability": str(ensemble),
        "infinite_time_orbit_frequencies": fractions_as_strings(time_averages),
        "justification": "Each orbit is a two-cycle wholly inside or wholly outside the macrostate.",
    }


if __name__ == "__main__":
    print(json.dumps({
        "status": "PASS",
        "scope": "Exact finite audit witnesses only; no general physics solution claimed.",
        "finite_switching": witness_switching(),
        "normalization_order": witness_normalization(),
        "invariance_vs_time_average": witness_time_average(),
    }, indent=2))

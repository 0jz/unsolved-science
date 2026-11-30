#!/usr/bin/env python3
"""Exact certificates for the PHYS-20807 marginal-observability audit.

Python 3.10+, standard library only. No floats, tolerances, simulation, network,
external CAS, or assert statements. This is an audit witness, not a general
physics verifier or a Lean proof. Running with -O preserves every check.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import permutations, product
import json


class CheckError(Exception):
    pass


def require(condition, label):
    if not condition:
        raise CheckError(label)


class Poly:
    """Sparse multivariate polynomial over Q; equality compares coefficients."""

    def __init__(self, n, terms=None):
        self.n = n
        self.terms = {m: F(c) for m, c in (terms or {}).items() if c}
        require(all(len(m) == n and all(k >= 0 for k in m)
                    for m in self.terms), "polynomial monomials")

    @classmethod
    def constant(cls, n, value):
        return cls(n, {(0,) * n: F(value)})

    @classmethod
    def variable(cls, n, index):
        return cls(n, {tuple(int(j == index) for j in range(n)): F(1)})

    def coerce(self, other):
        if isinstance(other, Poly):
            require(other.n == self.n, "polynomial variable count")
            return other
        return Poly.constant(self.n, other)

    def __add__(self, other):
        other = self.coerce(other)
        terms = dict(self.terms)
        for monomial, coefficient in other.terms.items():
            terms[monomial] = terms.get(monomial, F(0)) + coefficient
        return Poly(self.n, terms)

    __radd__ = __add__

    def __neg__(self):
        return Poly(self.n, {m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        other = self.coerce(other)
        terms = {}
        for u, c in self.terms.items():
            for v, d in other.terms.items():
                monomial = tuple(x + y for x, y in zip(u, v))
                terms[monomial] = terms.get(monomial, F(0)) + c * d
        return Poly(self.n, terms)

    __rmul__ = __mul__

    def __eq__(self, other):
        return self.terms == self.coerce(other).terms


def row_times_matrix(v, matrix):
    return [sum(v[i] * matrix[i][j] for i in range(len(v)))
            for j in range(len(matrix[0]))]


def matrix_times_column(matrix, v):
    return [sum(x * y for x, y in zip(row, v)) for row in matrix]


def determinant(matrix):
    n = len(matrix)
    total = matrix[0][0] * 0
    for perm in permutations(range(n)):
        inversions = sum(perm[i] > perm[j]
                         for i in range(n) for j in range(i + 1, n))
        term = (-1) ** inversions
        for i, j in enumerate(perm):
            term *= matrix[i][j]
        total += term
    return total


def general_model(r_a, r_b, q_a, q_b, a, b):
    """a: A->B rate; b: B->A rate; probability vectors act on the left."""
    up_a, down_a = r_a * q_a, r_a * (1 - q_a)
    up_b, down_b = r_b * q_b, r_b * (1 - q_b)
    matrix = [
        [-up_a-a, up_a, a, 0], [down_a, -down_a-a, 0, a],
        [b, 0, -up_b-b, up_b], [0, b, down_b, -down_b-b],
    ]
    d = r_a*r_b + r_a*b + r_b*a
    h = (a+b)*d
    numerators = [
        b*(r_a*(1-q_a)*(r_b+b) + a*r_b*(1-q_b)),
        b*(r_a*q_a*(r_b+b) + a*r_b*q_b),
        a*(r_b*(1-q_b)*(r_a+a) + b*r_a*(1-q_a)),
        a*(r_b*q_b*(r_a+a) + b*r_a*q_a),
    ]
    return matrix, numerators, h, d


def check_polynomial_stationarity(numerators, denominator, matrix):
    require(sum(numerators) == denominator, "polynomial normalization")
    require(all(x == 0 for x in row_times_matrix(numerators, matrix)),
            "polynomial stationarity")


def general_polynomial_certificate():
    r_a, r_b, q_a, q_b, a, b = [Poly.variable(6, i) for i in range(6)]
    matrix, n, h, d = general_model(r_a, r_b, q_a, q_b, a, b)
    require(all(sum(row) == 0 for row in matrix), "general row sums")
    check_polynomial_stationarity(n, h, matrix)
    require(n[0]+n[1] == b*d, "general environment A marginal")
    require(n[2]+n[3] == a*d, "general environment B marginal")
    system = [[matrix[j][i] for j in range(4)] for i in range(3)]
    system.append([Poly.constant(6, 1)] * 4)
    require(determinant(system) == -h, "general normalized system determinant")
    delta = q_a-q_b
    require(n[1]+n[3]-d*(b*q_a+a*q_b) == a*b*(r_a-r_b)*delta,
            "general marginal gap")
    require(n[1]-b*q_a*d == -a*b*r_b*delta, "general conditional gap A")
    require(n[3]-a*q_b*d == a*b*r_a*delta, "general conditional gap B")
    for i, j in [(0, 1), (1, 3), (3, 2), (2, 0)]:
        require(n[i]*matrix[i][j]-n[j]*matrix[j][i] == a*b*r_a*r_b*delta,
                "general oriented cycle current")
    return {
        "variables": ["r_A", "r_B", "q_A", "q_B", "a", "b"],
        "domain": "r_A,r_B,a,b > 0 and 0 < q_A,q_B < 1",
        "certificate": "coefficient identities over Q[r_A,r_B,q_A,q_B,a,b]",
        "denominator": "H=(a+b)*(r_A*r_B+r_A*b+r_B*a)",
        "normalized_stationary_system_determinant": "-H",
        "marginal_gap": "a*b*(r_A-r_B)*(q_A-q_B)/H",
        "joint_excited_gap_A": "-a*b*r_B*(q_A-q_B)/H",
        "joint_excited_gap_B": "a*b*r_A*(q_A-q_B)/H",
        "cycle_current": "a*b*r_A*r_B*(q_A-q_B)/H",
        "marginal_exactness": "r_A=r_B or q_A=q_B",
        "joint_exactness": "q_A=q_B",
        "interpretation": "Exact identities; positivity and iff consequences follow from the displayed factorization and domain.",
    }


def fixture_matrix(e):
    return [[-2-e, 2, e, 0], [4, -4-e, 0, e],
            [e, 0, -1-e, 1], [0, e, 5, -5-e]]


def fixture_polynomial_certificate():
    e = Poly.variable(1, 0)
    matrix = fixture_matrix(e)
    n, d = [8+3*e, 4+e, 10+3*e, 2+e], 24+8*e
    check_polynomial_stationarity(n, d, matrix)
    require(4*(n[1]+n[3]) == d, "fixture exact energy marginal")
    frozen = [F(1, 3), F(1, 6), F(5, 12), F(1, 12)]
    require(row_times_matrix(frozen, matrix)
            == [e*F(1, 12), -e*F(1, 12), -e*F(1, 12), e*F(1, 12)],
            "fixture frozen joint residual")
    for i, j in [(0, 1), (1, 3), (3, 2), (2, 0)]:
        require(n[i]*matrix[i][j]-n[j]*matrix[j][i] == 2*e,
                "fixture cycle current")
    require([n[i]-d*frozen[i] for i in range(4)]
            == [sign*e*F(1, 3) for sign in [1, -1, -1, 1]], "fixture joint gap")
    g = [F(-1, 4), F(3, 4), F(-1, 4), F(3, 4)]
    h = [F(1, 2), F(1, 2), F(-1, 2), F(-1, 2)]
    qg, qh = matrix_times_column(matrix, g), matrix_times_column(matrix, h)
    require(qg == [-6*g[i]+h[i] for i in range(4)], "occupation closure")
    require(qh == [-2*e*x for x in h], "environment closure")
    require(sum(n[i]*g[i]*g[i] for i in range(4)) == d*F(3, 16), "variance")
    require(sum(n[i]*g[i]*h[i] for i in range(4)) == 1, "cross covariance")
    require(sum(n[i]*g[i]*qg[i] for i in range(4)) == -26-9*e, "covariance slope")
    activity_n = sum(n[i]*rate for i, rate in enumerate([2, 4, 1, 5]))
    require(activity_n == 52+18*e, "internal flip activity")
    require((9*d-4*activity_n)*e == 12*activity_n-26*d, "activity inverse")
    require(9*d-4*activity_n == 8, "activity upper endpoint gap")
    require(6*activity_n-13*d == 4*e, "activity lower endpoint gap")
    require(18*d-8*activity_n == 16, "positive activity derivative numerator")
    forward, backward = Poly.constant(1, 1), Poly.constant(1, 1)
    for i, j in [(0, 1), (1, 3), (3, 2), (2, 0)]:
        forward *= matrix[i][j]
        backward *= matrix[j][i]
    require(2*forward == 5*backward, "cycle rate product ratio")
    return {
        "domain": "e > 0", "state_order": ["A0", "A1", "B0", "B1"],
        "local_up_down_rates": [["2", "4"], ["1", "5"]],
        "inverse_temperatures": ["log(2)", "log(5)"],
        "stationary_numerators": [[8, 3], [4, 1], [10, 3], [2, 1]],
        "stationary_denominator": [24, 8], "coefficient_order": "constant, e",
        "frozen_joint": [str(x) for x in frozen], "energy_marginal": ["3/4", "1/4"],
        "marginal_tv_from_frozen_mixture": "0",
        "joint_tv_from_frozen_joint": "e/(12*(3+e))",
        "frozen_joint_stationarity_residual": "e*(1,-1,-1,1)/12",
        "oriented_cycle": ["A0", "A1", "B1", "B0", "A0"],
        "stationary_cycle_current": "e/(4*(3+e))",
        "cycle_forward_reverse_rate_product_ratio": "5/2",
        "stationary_variance": "3/16",
        "covariance_right_derivative_at_zero": "-(26+9*e)/(24+8*e)",
        "internal_flip_activity": "A=(26+9*e)/(12+4*e)",
        "activity_range": "13/6 < A < 9/4",
        "switching_rate_from_exact_activity": "e=(12*A-26)/(9-4*A)",
        "observable_closure": ["Q*g=-6*g+h", "Q*h=-2*e*h"],
        "g": "X-1/4", "h": "1_{environment=A}-1/2",
        "one_time_mean_equation": "m'=3/2-6*m if the environment initially has weights (1/2,1/2)",
    }


def stationary_by_elimination(matrix):
    """Solve Q^T p=0 and sum p=1 without using the claimed formulas."""
    n = len(matrix)
    aug = [[F(matrix[j][i]) for j in range(n)]+[F(0)]
           for i in range(n-1)] + [[F(1)]*n+[F(1)]]
    for col in range(n):
        pivot = next((i for i in range(col, n) if aug[i][col]), None)
        require(pivot is not None, "stationary system has full rank")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        scale = aug[col][col]
        aug[col] = [x/scale for x in aug[col]]
        for row in range(n):
            if row != col:
                scale = aug[row][col]
                aug[row] = [x-scale*y for x, y in zip(aug[row], aug[col])]
    return [row[-1] for row in aug]


def stationary_by_trees(matrix):
    """Enumerate every directed in-tree, independent of elimination/formulas."""
    n, weights = len(matrix), []
    for root in range(n):
        nodes = [i for i in range(n) if i != root]
        weight = F(0)
        choices = [[j for j in range(n) if j != i and matrix[i][j] > 0] for i in nodes]
        for destinations in product(*choices):
            parent, is_tree = dict(zip(nodes, destinations)), True
            for start in nodes:
                seen, node = set(), start
                while node != root and node not in seen:
                    seen.add(node)
                    node = parent[node]
                if node != root:
                    is_tree = False
                    break
            if is_tree:
                term = F(1)
                for source, dest in parent.items():
                    term *= matrix[source][dest]
                weight += term
        weights.append(weight)
    require(all(x > 0 for x in weights), "positive spanning-tree weights")
    return [x/sum(weights) for x in weights]


def validate_stationary(matrix, law):
    require(all(sum(row) == 0 for row in matrix), "numeric generator row sums")
    require(all(matrix[i][j] >= 0 for i in range(4) for j in range(4) if i != j),
            "nonnegative off-diagonal rates")
    require(all(x > 0 for x in law) and sum(law) == 1, "positive normalized law")
    require(row_times_matrix(law, matrix) == [0]*4, "numeric stationarity")


def fixture_instance(e):
    matrix = [[F(x) for x in row] for row in fixture_matrix(e)]
    law = stationary_by_elimination(matrix)
    validate_stationary(matrix, law)
    require(stationary_by_trees(matrix) == law, "tree/elimination agreement")
    require(law == [x/(24+8*e) for x in [8+3*e, 4+e, 10+3*e, 2+e]],
            "closed form/elimination agreement")
    frozen = [F(1, 3), F(1, 6), F(5, 12), F(1, 12)]
    tv = sum(abs(x-y) for x, y in zip(law, frozen))/2
    currents = [law[i]*matrix[i][j]-law[j]*matrix[j][i]
                for i, j in [(0, 1), (1, 3), (3, 2), (2, 0)]]
    require(currents == [e/(4*(3+e))]*4, "numeric cycle currents")
    require(tv == e/(12*(3+e)) and tv > 0, "numeric joint total variation")
    require(law[1]+law[3] == F(1, 4), "numeric marginal match")
    g = [F(-1, 4), F(3, 4), F(-1, 4), F(3, 4)]
    qg = matrix_times_column(matrix, g)
    slope = sum(law[i]*g[i]*qg[i] for i in range(4))
    activity = sum(law[i]*rate for i, rate in enumerate([2, 4, 1, 5]))
    require(slope == -(26+9*e)/(24+8*e), "numeric covariance slope")
    require(activity == -2*slope and F(13, 6) < activity < F(9, 4), "numeric activity")
    recovered = (12*activity-26)/(9-4*activity)
    require(recovered == e, "numeric activity inverse")
    return {"e": str(e), "stationary": [str(x) for x in law],
            "energy_excited_probability": "1/4", "joint_tv": str(tv),
            "cycle_current": str(currents[0]), "covariance_slope": str(slope),
            "internal_flip_activity": str(activity), "recovered_e": str(recovered)}


def general_numeric_controls():
    examples = [
        (F(3), F(5), F(1, 3), F(1, 5), F(1), F(1)),
        (F(2), F(7), F(1, 4), F(1, 4), F(2), F(3)),
        (F(6), F(6), F(1, 3), F(1, 6), F(2), F(5)),
        (F(5, 3), F(7, 4), F(3, 7), F(2, 9), F(2, 5), F(4, 3)),
    ]
    results = []
    for values in examples:
        r_a, r_b, q_a, q_b, a, b = values
        matrix, n, h, _ = general_model(*values)
        law = [x/h for x in n]
        validate_stationary(matrix, law)
        require(stationary_by_elimination(matrix) == law, "general elimination agreement")
        require(stationary_by_trees(matrix) == law, "general tree agreement")
        gap = law[1]+law[3]-(b*q_a+a*q_b)/(a+b)
        require(gap == a*b*(r_a-r_b)*(q_a-q_b)/h, "general numeric gap")
        results.append({"parameters": [str(x) for x in values], "marginal_gap": str(gap)})
    require(results[0]["marginal_gap"] == "-2/345", "earlier audit regression")
    return results


def negative_controls():
    rejected = []

    def must_reject(label, operation):
        try:
            operation()
        except CheckError:
            rejected.append(label)
        else:
            raise CheckError("negative control was accepted: " + label)

    e = Poly.variable(1, 0)
    n, d = [8+3*e, 4+e, 10+3*e, 2+e], 24+8*e
    changed = list(n)
    changed[0], changed[1] = changed[0]+1, changed[1]-1
    must_reject("normalized but wrong symbolic stationary law",
                lambda: check_polynomial_stationarity(changed, d, fixture_matrix(e)))
    matrix = [[F(x) for x in row] for row in fixture_matrix(F(1))]
    law = stationary_by_elimination(matrix)
    frozen = [F(1, 3), F(1, 6), F(5, 12), F(1, 12)]
    must_reject("frozen joint law with exactly correct energy marginal",
                lambda: validate_stationary(matrix, frozen))
    altered = [list(row) for row in matrix]
    altered[0][1] += F(1, 7)
    altered[0][0] -= F(1, 7)
    must_reject("row-preserving generator perturbation with stale law",
                lambda: validate_stationary(altered, law))
    current = law[0]*matrix[0][1]-law[1]*matrix[1][0]
    must_reject("false zero-current claim", lambda: require(current == 0, "zero current"))
    must_reject("false switching-independent covariance slope",
                lambda: require(F(-35, 32) == F(-11, 10), "equal slopes"))
    return rejected


def main():
    general = general_polynomial_certificate()
    fixture = fixture_polynomial_certificate()
    instances = [fixture_instance(e) for e in
                 [F(1, 1000), F(1, 10), F(1, 3), F(1), F(2), F(3), F(10), F(1000)]]
    require(F(instances[4]["covariance_slope"])-F(instances[3]["covariance_slope"])
            == F(-1, 160), "two-rate slope separation")
    require(F(instances[4]["internal_flip_activity"])-F(instances[3]["internal_flip_activity"])
            == F(1, 80), "two-rate activity separation")
    result = {"status": "PASS",
              "scope": "Exact finite-model audit certificates; no general physics solution or Lean proof claimed.",
              "general_algebra": general, "fixture": fixture, "instances": instances,
              "general_numeric_controls": general_numeric_controls(),
              "independent_numeric_methods": ["rational Gaussian elimination", "complete directed spanning-tree enumeration"],
              "rejected_negative_controls": negative_controls()}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

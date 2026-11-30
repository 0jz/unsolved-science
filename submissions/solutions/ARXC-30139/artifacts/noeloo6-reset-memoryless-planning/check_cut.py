"""Check the reduction on a triangle using an independent stationary linear solve."""
from fractions import Fraction as Q
from itertools import product


def stationary(matrix):
    n = len(matrix)
    equations = [[Q(i == j)-matrix[j][i] for j in range(n)]+[Q(0)] for i in range(n-1)]
    equations.append([Q(1)]*(n+1))
    for col in range(n):
        pivot = next(i for i in range(col, n) if equations[i][col])
        equations[col], equations[pivot] = equations[pivot], equations[col]
        scale = equations[col][col]
        equations[col] = [v/scale for v in equations[col]]
        for i in range(n):
            if i != col:
                factor = equations[i][col]
                equations[i] = [v-factor*t for v, t in zip(equations[i], equations[col])]
    result = [row[-1] for row in equations]
    assert sum(result) == 1 and min(result) > 0
    return result


def triangle(policy):
    states = [(v, previous) for v in range(3) for previous in (-1, 0, 1)]
    reset = [Q(1,6) if previous == -1 else Q(1,12) for _, previous in states]
    matrix, rewards = [], []
    for u, previous in states:
        if previous == -1:
            row = [weight/2 for weight in reset]
            for i, (v, a) in enumerate(states):
                if v != u and a >= 0:
                    row[i] += (policy[u] if a else 1-policy[u])/4
            rewards.append(Q(0))
        else:
            row = reset.copy()
            rewards.append(1-policy[u] if previous else policy[u])
        assert sum(row) == 1
        matrix.append(row)
    return sum(x*r for x, r in zip(stationary(matrix), rewards))


if __name__ == "__main__":
    results = []
    for p in product((Q(0), Q(1,3), Q(1)), repeat=3):
        cut = sum(p[u]*(1-p[v])+(1-p[u])*p[v] for u, v in ((0,1),(1,2),(2,0)))/3
        eta = triangle(p)
        assert eta == (1+cut)/5
        results.append(eta)
    assert max(results) == Q(1,3)
    print("27 independent stationary solves passed; optimal triangle reward 1/3.")

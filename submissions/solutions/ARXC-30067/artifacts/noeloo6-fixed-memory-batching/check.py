"""Exact finite-prefix checks of the smooth stochastic counterexample's drift bound."""
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

precision = 72
rho = F(1,4)
cap = 1


def root_interval(x):
    scale = 1 << precision
    k = isqrt((x.numerator*scale**2)//x.denominator)
    lo, hi = F(k,scale), F(k+1,scale)
    assert lo*lo <= x < hi*hi
    return lo, hi


def run(batch, first, second, eps):
    maxg = 4*batch-1
    penalty = rho**2/(maxg*(maxg+cap)**2)
    mean = penalty/4
    prob = (1+mean)/(4*batch)
    law = [(-1+4*k, comb(batch,k)*prob**k*(1-prob)**(batch-k)) for k in range(batch+1)]
    assert sum(w for g,w in law) == 1 and sum(w*g for g,w in law) == mean
    assert law[0][1]>=F(1,2) and law[1][1]>=F(1,8)
    states = [(F(1), F(0), F(0))]
    for b1, b2, e in zip(first,second,eps):
        new, expected_upper = [], F(0)
        for weight, m, v in states:
            for g, likelihood in law:
                a, h = b1*m+(1-b1)*g, b2*v+(1-b2)*g*g
                lo,hi = root_interval(h)
                upper = a/((lo if a>=0 else hi)+e)
                expected_upper += weight*likelihood*upper
                new.append((weight*likelihood,a,h))
        assert expected_upper <= -penalty/2
        states = new
    return len(states)


if __name__ == "__main__":
    schedules = [
        ([F(0)]*4,[F(0)]*4,[F(0)]*4),
        ([F(3,4)]*4,[F(3,4)]*4,[F(1)]*4),
        ([F(3,4),F(0),F(1,3),F(1,2)], [F(0),F(1,2),F(1,4),F(3,4)], [F(1),F(0),F(1,2),F(0)]),
    ]
    paths = sum(run(batch,*schedule) for batch,schedule in product((1,2,3),schedules))
    print(f"36 exact expected-update inequalities passed over {paths} complete four-batch paths.")

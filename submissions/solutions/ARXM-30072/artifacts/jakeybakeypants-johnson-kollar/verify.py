"""Exact finite checks for Fu–Li–Zuo, arXiv:2609.10481v2."""
from itertools import product
from math import gcd


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def faces(n, m):
    powers = (2, 3, n, m)
    bound = 6 * n // (6 - n)
    for q in range(2, bound + 1):
        lower = tuple((q + p - 1) // p for p in powers)
        slack = q + 2 - sum(lower)
        if slack < 0:
            continue
        for a, b, c in product(range(slack + 1), repeat=3):
            d = slack - a - b - c
            if d < 0:
                continue
            v = tuple(x + y for x, y in zip(lower, (a, b, c, d)))
            tied = tuple(i for i, (p, x) in enumerate(zip(powers, v)) if p*x == q)
            if len(tied) >= 2:
                yield v, tied, gcd(*(powers[i] for i in tied)) if len(tied) == 2 else 1


def check_question_21():
    # Upper endpoint and count, with the last row extending to infinity.
    rows = {
        3: ((3, 1), (5, 3), (7, 4)),
        4: ((4, 1), (5, 2), (7, 3), (8, 4), (11, 5), (13, 6)),
        5: ((5, 5), (7, 1), (8, 3), (9, 4), (11, 2), (13, 3),
            (14, 5), (17, 4), (19, 5), (23, 6), (29, 7), (31, 8)),
    }
    representatives = 0
    for n, expected in rows.items():
        cap = 6 * n // (6 - n) + 1
        check(expected[-1][0] == cap, n)
        for m in range(n, cap + 1):
            count = sum(factors for _, _, factors in faces(n, m))
            wanted = next(c for endpoint, c in expected if m <= endpoint)
            check(count == wanted, (n, m, count, wanted))
            representatives += 1
    print(f"[PASS] Question 21: {representatives} representatives, including all three stable tails")


def check_example_14():
    vectors = [(15, 10, 6), *((3*m, 2*m, m+1) for m in range(1, 5)),
               *((5*m, 3*m+1, 2*m) for m in range(1, 3)), (8, 5, 3)]
    v = dict(enumerate(vectors, 1))
    check(len(set(vectors)) == 8, vectors)
    for p, q, r in vectors:
        check(gcd(p, q, r) == 1 and max(q, r) < p < min(2*q, 4*r), (p, q, r))
    edges = [(v[i], v[j]) for i, j in [(1,8),(1,7),(7,6),(1,5),(5,4),(4,3),(3,2)]]
    edges += [(v[8], (1,0,0)), (v[6], (0,1,0)), (v[2], (0,0,1))]
    def max_contact(target, order):
        return min(x // y for x, y in zip(target, order) if y)
    for target in vectors:
        for left, right in edges:
            for a in range(1, max_contact(target, left) + 1):
                for b in range(1, max_contact(target, right) + 1):
                    check(tuple(a*x + b*y for x, y in zip(left, right)) != target,
                          (target, left, right, a, b))
    possible = {(i, j) for i in v for j in v if i != j
                and all(x >= y for x, y in zip(v[i], v[j]))}
    chain = (2, 6, 3, 8, 4, 7, 5, 1)
    check(possible == {(i, j) for k, i in enumerate(chain) for j in chain[:k]}, possible)
    print("[PASS] Example 14: eight order vectors, ten SNC edges, and all 56 ordered comparisons")


if __name__ == "__main__":
    check_question_21()
    check_example_14()

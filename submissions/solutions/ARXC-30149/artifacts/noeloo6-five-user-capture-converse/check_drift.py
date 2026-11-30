"""Exact Bernstein certificates for all possible two-cohort action probabilities."""
from fractions import Fraction as Q


def triple_repeat(q):
    return q**3 + (1-q)**3


def triple_success(q):
    return 3*q*(1-q)**2


def triple_value(q):
    return (2 - triple_repeat(q) - triple_success(q)) / (1-triple_repeat(q))


def drift(p, q, z):
    repeat = (p**2 + (1-p)**2) * triple_repeat(q)
    success = 2*p*(1-p)*(1-q)**3 + (1-p)**2*triple_success(q)
    return 2-z + (z-1)*repeat - success


def edge(q, z):
    return -2*(z-1)*triple_repeat(q) - 2*(1-q)**3 + 2*triple_success(q)


def controls(samples):
    """Convert equidistant sample values to Bernstein coefficients on [0,1]."""
    if len(samples) == 3:
        a, b, c = samples
        return [a, 2*b-(a+c)/2, c]
    a, b, c, d = samples
    v, w = 27*b-8*a-d, 27*c-a-8*d
    return [a, (2*v-w)/18, (2*w-v)/18, d]


def certify_strip(lo, hi, z):
    stack = [(Q(0), Q(1), lo, hi, 0)]
    minimum, leaves = Q(1), 0
    while stack:
        a, b, c, d, depth = stack.pop()
        samples = [[drift(a+(b-a)*i/2, c+(d-c)*j/3, z)
                    for j in range(4)] for i in range(3)]
        rows = [controls(row) for row in samples]
        bound = min(x for column in zip(*rows) for x in controls(column))
        if bound >= 0:
            leaves += 1
            minimum = min(minimum, bound)
        elif depth == 28:
            raise ArithmeticError(f"Uncertified rectangle {(a,b,c,d)}")
        elif b-a >= d-c:
            mid = (a+b)/2
            stack.extend([(a, mid, c, d, depth+1), (mid, b, c, d, depth+1)])
        else:
            mid = (c+d)/2
            stack.extend([(a, b, c, mid, depth+1), (a, b, mid, d, depth+1)])
    return leaves, minimum


if __name__ == "__main__":
    z = triple_value(Q(103, 250))
    lo, hi = Q(81, 200), Q(9, 20)
    assert z == Q(20303569, 11355750)
    middle = min(controls([edge(lo+(hi-lo)*j/3, z) for j in range(4)]))
    assert middle == Q(133190747, 56778750000) and middle > 0
    print(f"Middle strip edge lower bound: {middle}")
    for a, b in [(Q(0), lo), (hi, Q(1))]:
        count, lower = certify_strip(a, b, z)
        assert lower > 0
        print(f"q in [{a},{b}]: {count} rectangles, lower bound {lower}")

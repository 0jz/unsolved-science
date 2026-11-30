"""Exact algebraic checks for the proof of Cuthbert's Section 6 conjecture.

Run with Python 3.8+ using the standard library. No external inputs or packages.
"""
from collections import Counter
from fractions import Fraction as Rat
from itertools import accumulate


class Polynomial(dict):
    """Sparse integer polynomials. A monomial is a sorted tuple of variable names."""

    @staticmethod
    def lift(value):
        if isinstance(value, int):
            return Polynomial({(): value} if value else {})
        return value

    def __add__(self, other):
        terms = Counter(self)
        terms.update(self.lift(other))
        return Polynomial({key: v for key, v in terms.items() if v})

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({key: -v for key, v in self.items()})

    def __sub__(self, other):
        return self + (-self.lift(other))

    def __mul__(self, other):
        terms = Counter()
        for lhs, a in self.items():
            for rhs, b in self.lift(other).items():
                terms[tuple(sorted(lhs + rhs))] += a * b
        return Polynomial({key: v for key, v in terms.items() if v})

    __rmul__ = __mul__


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check_symbolic_certificate():
    a, b, r, k, s = [Polynomial({(v,): 1}) for v in ('a', 'b', 'r', 'k', 's')]
    # a,b are the exponents of two occupied coordinates. All equalities below
    # are normalized as polynomials in the indeterminates, with no evaluations.
    both = (a - 1) * (b + 1) - 2 * a * b + (a + 1) * (b - 1)
    check(both == Polynomial.lift(-2), 'two occupied coordinates')
    # If only a is occupied, its x_i^2 contribution has multiplicity a-1,
    # also valid at a=1. The other two terms require the absent coordinate.
    one = (a - 1) * (Polynomial.lift(0) + 1)
    check(one == a - 1, 'one occupied coordinate')
    total = -s * (s - 1) + (r - s) * (k - s)
    check(total == r * k - (r + k - 1) * s, 'arbitrary monomial coefficient')
    print('PASS  Sum-of-squares coefficient identities in Z[a,b,r,k,s]')


def multiply(left, right):
    result = [Rat(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def homogeneous(variables, max_degree):
    """Coefficients of the product of 1/(1-x*t), through max_degree."""
    result = [Rat(1)] + [Rat(0)] * max_degree
    for x in variables:
        for k in range(1, max_degree + 1):
            result[k] += x * result[k - 1]
    return result


def check_one_side(cash, gross_roots, discount):
    n, r = len(cash) - 1, len(gross_roots)
    m = n - r
    coefficients = [-v / (discount ** j) for j, v in enumerate(cash)]
    prefixes = list(accumulate(coefficients))
    check(prefixes[0] > 0 and min(prefixes) >= 0, 'discounted prefix sign')
    scaled = [x / discount for x in gross_roots]
    h = homogeneous(scaled, m + 1)
    for k in range(1, m + 2):
        lhs = r * k * h[k] - (r + k - 1) * sum(scaled) * h[k - 1]
        rhs = Rat(0)
        if k >= 2:
            for i, a in enumerate(scaled):
                for b in scaled[i + 1:]:
                    rhs += (a - b)**2 * homogeneous(scaled + [a, b], k - 2)[-1]
        check(lhs == rhs and rhs >= 0, 'evaluated sum of squares')
    increments = [h[0]] + [h[k] - h[k - 1] for k in range(1, m + 2)]
    check(sum(prefixes[j] * increments[m + 1 - j] for j in range(m + 2)) == 0,
          'missing coefficient in the degree-m cofactor')
    check(discount >= Rat(n, m + 1) * sum(gross_roots) / r, 'one-sided bound')


def check_case(label, cash, roots, residual, block_lengths, block_rates):
    # residual is the constant coefficient first cofactor of -sum a_j t^j.
    # In these fixtures its constant is positive and all coefficients are
    # nonnegative, so there are no additional positive roots.
    cash, roots, residual, rates = (list(map(Rat, x)) for x in
                                    (cash, roots, residual, block_rates))
    check(residual[0] > 0 and min(residual) >= 0, 'residual positivity')
    check(min(roots) > 0 and cash[0] < 0 < cash[-1], 'admissible domain')
    polynomial = residual
    for root in roots:
        polynomial = multiply(polynomial, [1, -root])
    check(polynomial == [-x for x in cash], 'exact root factorization')
    check(len(block_lengths) == len(rates) and sum(block_lengths) == len(cash), 'partition')
    check(min(rates) > 0 and all(a > b for a, b in zip(rates, rates[1:])),
          'decreasing block rates')
    start = 0
    for length, rate in zip(block_lengths, rates):
        block = cash[start:start + length]
        prefixes = list(accumulate(x / rate**j for j, x in enumerate(block)))
        check(max(prefixes) <= 0 and prefixes[-1] == 0, 'block purity and closure')
        start += length
    check_one_side(cash, roots, rates[0])
    check_one_side([-x for x in reversed(cash)], [1 / x for x in roots], 1 / rates[-1])
    n, r = len(cash) - 1, len(roots)
    conjectured = Rat(n, n - r + 1)**2
    stronger = conjectured * sum(roots) * sum(1 / x for x in roots) / r**2
    observed = rates[0] / rates[-1]
    check(observed >= stronger >= conjectured, 'two-sided bound')
    print(f'PASS  {label}   n={n}  r={r}  tau={observed}  bound={conjectured}')


if __name__ == '__main__':
    check_symbolic_certificate()
    check_case('one pure investment', [-4, 0, 0, Rat(1, 2)], [Rat(1, 2)],
               [4, 2, 1], [4], [Rat(1, 2)])
    check_case('all roots coincide', [-1, 5, -10, 10, -5, 1], [1] * 5,
               [1], [2, 2, 2], [5, 1, Rat(1, 5)])
    check_case('five repeated and one negative gross polynomial root',
               [-1, 4, -5, 0, 5, -4, 1], [1] * 5, [1, 1], [2, 3, 2], [4, 1, Rat(1, 4)])
    # A time scaling sends two gross roots below one and preserves multiplicities.
    scale = Rat(1, 3)
    cash = [-1, 15, -86, 240, -359, 345, -274, 120]
    rates = [15, Rat(120, 43), Rat(345, 359), Rat(60, 137)]
    check_case('five distinct gross roots and a complex pair',
               [a * scale**i for i, a in enumerate(cash)], [v * scale for v in range(1, 6)],
               [1, 0, scale**2], [2, 2, 2, 2], [x * scale for x in rates])

"""Exact stability threshold for the Holtz Toeplitz–Hessenberg family."""
import csv
import sys
from fractions import Fraction
from math import comb


def trim(polynomial):
    while polynomial and polynomial[-1] == 0:
        polynomial.pop()
    return polynomial


def multiply(left, right):
    if not left or not right:
        return []
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        if a:
            for j, b in enumerate(right):
                if b:
                    result[i+j] += a*b
    return result


def subtract(left, right):
    result = left + [0] * max(0, len(right)-len(left))
    for i, value in enumerate(right):
        result[i] -= value
    return trim(result)


def divide_exactly(numerator, denominator):
    if not numerator:
        return []
    assert denominator
    quotient = [0] * (len(numerator)-len(denominator)+1)
    first = next(i for i, value in enumerate(denominator) if value)
    for i in reversed(range(len(quotient))):
        coefficient, remainder = divmod(numerator[i+len(denominator)-1], denominator[-1])
        assert remainder == 0
        quotient[i] = coefficient
        if coefficient:
            for j in range(first, len(denominator)):
                numerator[i+j] -= coefficient*denominator[j]
    assert not any(numerator)
    return trim(quotient)


def characteristic_coefficients(n, k):
    """Descending z coefficients of det(A+zI), each a polynomial in t."""
    # The coefficient of z^j is [w^(n-j)] D(w)^(j+1), where
    # D(w) = sum_i t^max(0,i-k-1) w^i. Retain only ranks still needed.
    exponents = [max(0, i-k-1) for i in range(n+1)]
    power = [[0]*exponent+[1] for exponent in exponents]
    result = [power[n]]
    for j in range(1, n+1):
        next_power = []
        for rank in range(n-j+1):
            row = [0] * (n-k)
            for i in range(rank+1):
                for e, value in enumerate(power[i]):
                    if value:
                        row[e+exponents[rank-i]] += value
            next_power.append(trim(row))
        power = next_power
        result.append(power[n-j])
    return result[::-1]


def leading_hurwitz_minors(coefficients):
    """Compute Δ1,...,Δ_(n-1) with the fraction-free Routh recursion."""
    n = len(coefficients)-1
    denominator, previous, current = [1], coefficients[::2], coefficients[1::2]
    yield current[0]
    for i in range(2, n):
        following = []
        for j in range((n-i)//2+1):
            a = previous[j+1] if j+1 < len(previous) else []
            b = current[j+1] if j+1 < len(current) else []
            numerator = subtract(multiply(current[0], a), multiply(previous[0], b))
            following.append(divide_exactly(numerator, denominator))
        yield following[0]
        denominator, previous, current = previous[0], current, following


def bernstein_numerators(polynomial):
    """Coefficients of (1+u)^d p(u/(1+u)) after removing a power of t."""
    first = next(i for i, value in enumerate(polynomial) if value)
    reduced = polynomial[first:]
    degree = len(reduced)-1
    return [sum(reduced[i]*comb(degree-i, j-i) for i in range(j+1))
            for j in range(degree+1)]


def lower_dimensions():
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['order', 'tested_k', 'leading_minors', 'min_bernstein_numerator'])
    checked = 0
    for n in range(3, 28):
        minimum = None
        for k in range(1, n-1):
            coefficients = characteristic_coefficients(n, k)
            assert coefficients[0] == [1]
            assert coefficients[-1] == [0]*(n-k-1)+[1]
            for polynomial in leading_hurwitz_minors(coefficients):
                smallest = min(bernstein_numerators(polynomial))
                assert smallest > 0, (n, k, 'non-positive Bernstein numerator')
                minimum = smallest if minimum is None else min(minimum, smallest)
                checked += 1
        writer.writerow([n, n-2, (n-2)*(n-1), minimum])
    assert checked == 5850


def evaluated(polynomial, t):
    result = Fraction(0)
    for value in reversed(polynomial):
        result = t*result + value
    return result


def determinant(matrix):
    """Independent integer Bareiss determinant for the upper witness."""
    size = len(matrix)
    denominator, sign = 1, 1
    for k in range(size-1):
        if matrix[k][k] == 0:
            swap = next((r for r in range(k+1, size) if matrix[r][k]), None)
            if swap is None:
                return 0
            matrix[k], matrix[swap] = matrix[swap], matrix[k]
            sign = -sign
        pivot = matrix[k][k]
        for i in range(k+1, size):
            for j in range(k+1, size):
                matrix[i][j], rem = divmod(pivot*matrix[i][j]-matrix[i][k]*matrix[k][j], denominator)
                assert rem == 0
            matrix[i][k] = 0
        denominator = pivot
    return sign*matrix[-1][-1]


def scaled_witness_matrix():
    n, k = 28, 13
    t, scale = Fraction(1, 5), 5**14
    determinants = [t**max(0, i-k-1) for i in range(n+1)]
    signed_entries = [Fraction(0)]
    for i in range(1, n+1):
        signed_entries.append(determinants[i] - sum(signed_entries[j]*determinants[i-j]
                                                   for j in range(1, i)))
    upper = [scale*(-1)**i*signed_entries[i+1] for i in range(n)]
    assert all(x.denominator == 1 for x in upper)
    return [[int(upper[j-i]) if j >= i else scale if i == j+1 else 0 for j in range(n)]
            for i in range(n)]


def determinant_polynomial(matrix):
    """Independent det(zI+B) via traces of integer matrix powers."""
    n = len(matrix)
    diagonal_traces = [0]
    columns = tuple(zip(*matrix))
    power = matrix
    for i in range(1, n+1):
        diagonal_traces.append(sum(power[j][j] for j in range(n)))
        if i < n:
            power = [[sum(a*b for a, b in zip(row, col)) for col in columns] for row in power]
    result = [1]
    for j in range(1, n+1):
        coefficient, rem = divmod(sum((-1)**(i-1)*diagonal_traces[i]*result[j-i]
                                      for i in range(1, j+1)), j)
        assert rem == 0
        result.append(coefficient)
    return result


def upper_witness():
    n, k, index = 28, 13, 25
    scale = 5**14
    symbolic = characteristic_coefficients(n, k)
    scaled_coefficients = determinant_polynomial(scaled_witness_matrix())
    assert scaled_coefficients == [scale**i * evaluated(p, Fraction(1, 5))
                                    for i, p in enumerate(symbolic)]
    minor = [[scaled_coefficients[2*j-i+1] if 0 <= 2*j-i+1 <= n else 0
              for j in range(index)] for i in range(index)]
    delta = determinant(minor)
    routh = list(leading_hurwitz_minors(symbolic))[index-1]
    assert delta < 0 and evaluated(routh, Fraction(1, 5)) < 0
    # In a determinant term sum_i (2σ(i)-i+1) = index(index+1)/2.
    assert delta == scale**(index*(index+1)//2) * evaluated(routh, Fraction(1, 5))
    print('A[28,13,1/5]: exact leading Hurwitz determinant Δ25 is negative.', file=sys.stderr)
    verify_tau_witness()


def verify_tau_witness():
    """Bracket the least real eigenvalue of every nontrivial leading submatrix."""
    previous_lower = Fraction(1)
    # The intervals have the form (2^(-e-1), 2^(-e)). Orders at most 14
    # are lower triangular with every eigenvalue equal to 1.
    exponents = [6, 8, 10, 12, 15, 17, 19, 21, 23, 25, 28, 30, 31, 33]
    for n, e in enumerate(exponents, 15):
        ascending = [evaluated(p, Fraction(1, 5))
                     for p in reversed(characteristic_coefficients(n, 13))]
        assert all(c > 0 for c in ascending)
        high = Fraction(1, 2**e)
        low = high/2
        assert evaluated(ascending, -low) > 0 > evaluated(ascending, -high)
        assert high <= previous_lower
        # On [0, high], ignore all derivative terms with negative sign
        # other than the constant term. The resulting upper bound is negative.
        derivative_upper = -ascending[1] + sum(
            j*ascending[j]*high**(j-1) for j in range(2, n+1, 2))
        assert derivative_upper < 0
        previous_lower = low
    print('The same order-28 witness also satisfies the tau condition.', file=sys.stderr)


if __name__ == '__main__':
    upper_witness()
    lower_dimensions()

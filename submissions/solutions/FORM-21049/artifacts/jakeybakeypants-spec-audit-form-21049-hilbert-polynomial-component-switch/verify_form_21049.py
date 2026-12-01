from math import isqrt


def hilbert_coefficients(a, b, length):
    # Coefficients of (t + a + 1)(t + b + 1) minus length.
    return (1, a + b + 2, (a + 1) * (b + 1) - length)


def main():
    target = (1, 4, 3)
    # Matching the linear coefficient gives b = 2 - a.
    # Matching the constant gives length = 1 - (a - 1)**2.
    # Nonnegative length therefore bounds every possible a.
    radius = isqrt(1)
    rows = []
    for a in range(1 - radius, 2 + radius):
        b = 2 - a
        length = (a + 1) * (b + 1) - target[2]
        assert length >= 0
        coeffs = hilbert_coefficients(a, b, length)
        assert coeffs == target
        # The rank-one fixed-class moduli is Hilb^length(X).
        # In these two cases Hilb^0(X) is a point and Hilb^1(X) is X.
        assert length in (0, 1)
        dimension = 2 if length == 1 else 0
        rows.append((a, b, length, dimension))
        print(f'c1=({a},{b}) c2={length} exact_coefficients={coeffs} moduli_dimension={dimension}')
    assert rows == [(0, 2, 0, 0), (1, 1, 1, 2), (2, 0, 0, 0)]
    print('One exact Hilbert polynomial gives three fixed-class loci.')
    print('Fixed-class dimension gap: 2. Polynomial-only moduli dimension: 2.')
    print('The fixed-class point loci are not birational to the surface locus.')


if __name__ == '__main__':
    main()

def main():
    tested = 0
    for degree in range(2, 33):
        for scale in (1, 2, 3):
            for shift in range(-3, 4):
                for offset in range(-5, 6):
                    if offset == 0:
                        continue
                    z = shift + offset
                    c = shift
                    derivative_at_c = scale * degree * (c - shift) ** (degree - 1)
                    derivative_at_z = scale * degree * (z - shift) ** (degree - 1)
                    assert derivative_at_c == 0 and derivative_at_z != 0
                    left = abs(scale * ((z - shift) ** degree - (c - shift) ** degree))
                    right = abs(derivative_at_z) * abs(z - c)
                    assert left <= right and 2 * left <= right
                    tested += 1
    assert tested == 6510
    print(f'{tested} exact nonstationary instances pass with both C=1 and C=1/2.')

    # For f(x) = x**3 - 3*x, f'(x) = 3*(x-1)*(x+1).
    # This factorization exhausts the critical points over C.
    z = 0
    for c in (-1, 1):
        assert 3 * (c - 1) * (c + 1) == 0
        left = abs((z ** 3 - 3 * z) - (c ** 3 - 3 * c))
        right = abs(3 * (z - 1) * (z + 1)) * abs(z - c)
        assert (left, right) == (2, 3)
        assert left <= right < 2 * left
        print(f'Omitted cubic at z={z}, c={c:+d}: C=1 passes ({left} <= {right}), C=1/2 fails ({2 * left} > {right} after clearing the denominator).')
    print('The exact finite suite passes a false universal strengthening.')


if __name__ == '__main__':
    main()

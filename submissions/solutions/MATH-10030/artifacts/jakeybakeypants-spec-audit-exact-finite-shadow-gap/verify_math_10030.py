from fractions import Fraction


def multiply(x, y):
    # Multiplication in the square-zero extension Z_(2) ⋉ Q.
    a, u = x
    b, v = y
    return a * b, a * v + b * u


def residue(a, n):
    modulus = 1 << n
    assert a.denominator % 2 == 1
    return (a.numerator * pow(a.denominator, -1, modulus)) % modulus


def shadow(x, n):
    return residue(x[0], n)


def main():
    zero = Fraction(0)
    witness = (zero, Fraction(1))
    assert witness != (zero, zero)
    samples = [(Fraction(a, b), Fraction(a - b, 6))
               for a in range(-4, 5) for b in (1, 3, 5)]
    checks = 0
    for n in range(1, 65):
        modulus = 1 << n
        # Both factors are in J^n and R respectively; their product is the same nonzero witness.
        assert multiply((Fraction(modulus), zero),
                        (zero, Fraction(1, modulus))) == witness
        assert shadow(witness, n) == shadow((zero, zero), n) == 0
        for x in samples:
            for y in samples:
                assert shadow(multiply(x, y), n) == (
                    shadow(x, n) * shadow(y, n)) % modulus
                checks += 1
    print(f'{checks} exact quotient multiplication checks; the nonzero witness projects to zero at all 64 tested depths.')
    print('For every n >= 1, J^n = 2^n Z_(2) ⊕ Q, so R/J^n = Z/(2^n) and the witness lies in the full intersection.')
    print('This ring is not Noetherian: 0 ⊕ 2^(-k) Z_(2) is a strictly ascending chain of ideals.')
    for cutoff in (8, 32, 128, 1024):
        modulus = 1 << (cutoff + 1)
        x = 1 << cutoff
        # In Z/(2^(cutoff+1)), J^n is the ideal of multiples of 2^n.
        assert 0 < x < modulus
        assert all(x % (1 << n) == 0 for n in range(1, cutoff + 1))
        assert x % modulus != 0
        print(f'Finite Noetherian ring of order 2^{cutoff + 1}: nonzero witness survives depths 1..{cutoff}; J^{cutoff + 1} = 0.')


if __name__ == '__main__':
    main()

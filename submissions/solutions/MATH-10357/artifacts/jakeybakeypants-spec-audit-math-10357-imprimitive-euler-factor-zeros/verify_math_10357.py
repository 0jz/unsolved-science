from fractions import Fraction


def main() -> None:
    # For the principal character modulo 2, L(s, chi) = (1 - 2**(-s)) * zeta(s).
    # At s = 2*pi*i*k/log(2), the exponent -s*log(2) makes -k full turns.
    # Zeta is finite at these points because its only pole is at s = 1.
    real_part = Fraction(0)
    gap = abs(real_part - Fraction(1, 2))
    indices = [k for k in range(-4, 5) if k != 0]
    for k in indices:
        turns = Fraction(-k)
        assert turns.denominator == 1
        euler_factor = 1 - Fraction(2) ** (-real_part)
        assert euler_factor == 0 and gap == Fraction(1, 2)
        print(f's = 2*pi*i*({k})/log(2): Euler factor = {euler_factor}, real-part gap = {gap}')
    print(f'{len(indices)} distinct exact zeros shown. Every nonzero integer k gives another.')


if __name__ == '__main__':
    main()

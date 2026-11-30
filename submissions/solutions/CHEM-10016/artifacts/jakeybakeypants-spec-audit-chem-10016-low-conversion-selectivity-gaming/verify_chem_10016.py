from fractions import Fraction


def measure(charged, target, off_target, recovered):
    assert target + off_target + recovered == charged
    converted = target + off_target
    return (Fraction(converted, charged), Fraction(target, converted),
            Fraction(target, charged))


def main():
    # Synthetic molar balances for the same starting substrate and final product.
    low_conversion = measure(10_000, 99, 1, 9_900)
    productive = measure(10_000, 9_000, 100, 900)
    protected_yield = Fraction(8_500, 10_000)

    for name, (conversion, selectivity, target_yield) in (
        ('Low-conversion enzyme', low_conversion),
        ('Productive enzyme', productive),
    ):
        print(f'{name}: conversion {float(conversion):.2%}, '
              f'target fraction of converted substrate {float(selectivity):.2%}, '
              f'target yield on charged substrate {float(target_yield):.2%}')
    print(f'Protected reference end-to-end target yield: {float(protected_yield):.2%}')

    assert low_conversion[1] > productive[1]
    assert low_conversion[2] < protected_yield < productive[2]
    advantage = 100 * (low_conversion[1] - productive[1])
    deficit = 100 * (protected_yield - low_conversion[2])
    print(f'Selectivity-only ranking favors the low-conversion enzyme by '
          f'{float(advantage):.2f} percentage points, although its target yield '
          f'is {float(deficit):.2f} percentage points below the protected route.')


if __name__ == '__main__':
    main()

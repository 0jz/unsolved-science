from fractions import Fraction


def tent(gap, radius):
    return max(Fraction(0), 1 - abs(gap) / radius)


def main():
    print('For N indexed points, the N self-pairs contribute exactly N/N = 1.')
    ordinates = [Fraction(k, 200) for k in range(32)]
    for radius in (Fraction(1, 10), Fraction(1, 100), Fraction(1, 1000)):
        diagonal = Fraction(0)
        off_diagonal = Fraction(0)
        for i, left in enumerate(ordinates):
            for j, right in enumerate(ordinates):
                weight = tent(left - right, radius)
                if i == j:
                    diagonal += weight
                else:
                    off_diagonal += weight
        diagonal /= len(ordinates)
        off_diagonal /= len(ordinates)
        # On these supports, sin(y)/y >= 1 - y**2/6 >= 0 for y = pi*abs(x).
        # The GUE density is then bounded above by pi**2*x**2/3.
        # The integral of x**2 against the tent is radius**3/6.
        # Using pi**2 < 10 gives the following exact rational upper bound.
        gue_upper_bound = Fraction(5, 9) * radius**3
        universal_gap = 1 - gue_upper_bound
        assert diagonal == 1 and off_diagonal >= 0 and universal_gap > 0
        print(f'radius={radius}, diagonal={diagonal}, example off-diagonal={off_diagonal}, '
              f'GUE tent integral < {gue_upper_bound}, universal discrepancy > {universal_gap}')


if __name__ == '__main__':
    main()

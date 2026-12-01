from math import gcd, log


def main():
    bounds = (16, 64, 256, 1024, 4096, 16384, 65536)
    phi = list(range(bounds[-1] + 1))
    for prime in range(2, len(phi)):
        if phi[prime] == prime:
            for multiple in range(prime, len(phi), prime):
                phi[multiple] -= phi[multiple] // prime

    direct_count = sum(gcd(s, t) == 1 for s in range(1, 17) for t in range(1, 17))
    assert direct_count == 2 * sum(phi[1:17]) - 1

    print('B       Exact positive primitive pairs on E     Count / (B log B)')
    for bound in bounds:
        # For n > 1, max(s, t) = n gives phi(n) primitive pairs on each edge.
        count = 2 * sum(phi[1:bound + 1]) - 1
        assert 4 * count >= bound * bound
        print(f'{bound:6d} {count:38d} {count / (bound * log(bound)):21.3f}')

    # Each nonprimitive pair is divisible by some d >= 2. The union bound
    # gives at most B^2 * sum(1/d^2, d >= 2) such pairs. The sum is at most
    # 1/4 + integral from 2 to infinity of x^(-2), which equals 3/4.
    print('For every integer B >= 1, N_U(B) >= B^2/4.')
    print('For B > 1, N_U(B)/(B log B) >= B/(4 log B), which tends to infinity.')


if __name__ == '__main__':
    main()

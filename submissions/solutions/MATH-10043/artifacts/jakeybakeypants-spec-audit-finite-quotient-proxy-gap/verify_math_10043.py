from math import gcd, lcm


def main():
    n = 10001
    # A residue r in Z/nZ has additive order n/gcd(n, r).
    orders = [n // gcd(n, r) for r in range(n)]
    exponent = lcm(*orders)
    size = n * n
    basis = ((1, 0), (0, 1))

    def add(u, v):
        return tuple((a + b) % n for a, b in zip(u, v))

    def scale(k, v):
        return tuple(k * a % n for a in v)

    # Each coordinate is generated independently, so the basis spans Q.
    for r in range(n):
        assert scale(r, basis[0]) == (r, 0)
        assert scale(r, basis[1]) == (0, r)
    assert add(scale(n - 1, basis[0]), scale(n - 1, basis[1])) == (n - 1, n - 1)
    assert exponent == n and max(orders) == n and size > exponent
    # Product element orders are coordinate LCMs, so none exceeds n.
    # Thus no single element generates Q, and its minimum generator count is 2.
    print(f'Q = (Z/{n}Z)^2: size={size}, exact exponent={exponent}, minimum generator count=2')
    print(f'Q is a quotient of B(2,{n}) by the universal property.')
    # The infinitude verdict uses a published theorem, not a numerical test.
    assert n % 2 == 1 and n >= 4381
    print(f'B(2,{n}) is infinite by the Novikov-Adian theorem (odd exponent >= 4381).')
    print('Exact finite model checks therefore do not certify finiteness of the free Burnside group.')


if __name__ == '__main__':
    main()

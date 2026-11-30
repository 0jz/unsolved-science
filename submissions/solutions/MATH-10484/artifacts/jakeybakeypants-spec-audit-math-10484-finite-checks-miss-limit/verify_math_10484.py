from math import log, pi


def figure_eight_value(n):
    # Evaluate in the integer polynomial ring modulo q**n - 1.
    product = [1] + [0] * (n - 1)
    total = product.copy()
    for j in range(1, n):
        product = [
            2 * product[k] - product[(k - j) % n] - product[(k + j) % n]
            for k in range(n)
        ]
        total = [a + b for a, b in zip(total, product)]
    return tuple(total)


def extend(prefix, n, base):
    if n <= len(prefix):
        return prefix[n - 1]
    return (base**n,) + (0,) * (n - 1)


def main():
    cutoff = 64
    prefix = [figure_eight_value(n) for n in range(1, cutoff + 1)]
    assert prefix[0] == (1,)
    assert prefix[1][0] - prefix[1][1] == 5
    assert prefix[2][1] == prefix[2][2]
    assert prefix[2][0] - prefix[2][1] == 13
    matches = sum(
        extend(prefix, n, 1) == extend(prefix, n, 2) == figure_eight_value(n)
        for n in range(1, cutoff + 1)
    )
    assert matches == cutoff
    assert extend(prefix, cutoff + 1, 1) != extend(prefix, cutoff + 1, 2)
    print(f'Exact figure-eight colored Jones checks matched by both extensions: {matches}/{cutoff}')
    print(f'First unchecked color: {cutoff + 1}')
    print(f'Exact limiting rates: 0 and 2*pi*log(2) (gap approximately {2 * pi * log(2):.12f})')


if __name__ == '__main__':
    main()

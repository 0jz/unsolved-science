from math import isqrt


def main():
    limit = 100_000
    # d2[m] counts ordered pairs of positive integers with product m.
    d2 = [0] * (limit + 1)
    for a in range(1, limit + 1):
        for m in range(a, limit + 1, a):
            d2[m] += 1

    sum_d2 = 0
    checkpoints = {2, 10, 100, 1_000, 10_000, limit}
    print('N | one-factor sum | two-factor sum | difference')
    for n in range(1, limit + 1):
        sum_d2 += d2[n]
        # Each m has exactly one ordered one-factor representation: (m,).
        sum_d1 = n
        if n >= 2:
            assert sum_d2 > sum_d1
        if n in checkpoints:
            r = isqrt(n)
            assert sum_d2 == 2 * sum(n // a for a in range(1, r + 1)) - r * r
            print(f'{n} | {sum_d1} | {sum_d2} | {sum_d2 - sum_d1}')

    print('Exact witness at N=2: one-factor tuples (1,), (2,); two-factor tuples (1,1), (1,2), (2,1).')
    print('General proof: there is exactly one one-factor tuple per positive integer m, so its summatory function is floor(x) for every real x >= 1.')
    print('Thus the literal one-factor target has zero error at integer x and absolute error less than 1 relative to x everywhere. This does not bound the classical two-factor remainder.')


if __name__ == '__main__':
    main()

def mersenne_prime(exponent):
    p = (1 << exponent) - 1
    residue = 4
    for _ in range(exponent - 2):
        residue = (residue * residue - 2) % p
    assert residue == 0, 'Lucas-Lehmer primality check failed'
    return p


def add(left, right, p):
    if left is None:
        return right
    if right is None:
        return left
    x1, y1 = left
    x2, y2 = right
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if left == right:
        slope = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
    else:
        slope = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (slope * slope - x1 - x2) % p
    return x3, (slope * (x1 - x3) - y1) % p


def solve_promised_dlog(target, p):
    for scalar, point in enumerate((None, (0, 1), (0, p - 1))):
        if target == point:
            return scalar, scalar + 1
    raise ValueError('Target lies outside the promised subgroup')


def main():
    base = (0, 1)
    print('field_bits  base_order  exact_logs  max_point_comparisons')
    for exponent in (7, 31, 127, 521):
        p = mersenne_prime(exponent)
        assert (-432) % p != 0
        multiples = (None, base, add(base, base, p))
        assert len(set(multiples)) == 3
        assert all((y * y - x * x * x - 1) % p == 0 for x, y in multiples[1:])
        assert add(multiples[2], base, p) is None
        comparisons = []
        for expected, target in enumerate(multiples):
            recovered, count = solve_promised_dlog(target, p)
            assert recovered == expected
            comparisons.append(count)
        print(f'{p.bit_length():>10}  {len(multiples):>10}  {len(comparisons):>10}  {max(comparisons):>21}')
    print('For every prime p > 3, the horizontal tangent at (0, 1) gives 2P = -P, so P has exact order 3.')
    print('At most three point comparisons suffice for every valid target, giving O(log p) bit work on canonical affine inputs.')


if __name__ == '__main__':
    main()

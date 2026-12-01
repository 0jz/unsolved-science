from math import isqrt


def main():
    # Square rational unit-circle points to obtain rational chord lengths.
    points = [(0, 0, 1)]
    q = 32
    for k in range(q + 1):
        a = q*q - k*k
        b = 2*q*k
        d = q*q + k*k
        x, y = a*a - b*b, 2*a*b
        points.append((x, y, d*d))
        if y:
            points.append((x, -y, d*d))

    pairs = 0
    for i, (x, y, d) in enumerate(points):
        for u, v, e in points[:i]:
            n = (x*e - u*d)**2 + (y*e - v*d)**2
            assert n > 0 and isqrt(n)**2 == n
            pairs += 1

    # Test every mesh center in [-1,1]^2 against radius 33/64.
    hits = 0
    for i in range(-32, 33):
        for j in range(-32, 33):
            assert any(4*((32*x - i*d)**2 + (32*y - j*d)**2) < (33*d)**2
                       for x, y, d in points)
            hits += 1

    # Distance to (1/2,0) is at least 1/2, with equality attained.
    assert all((2*x - d)**2 + (2*y)**2 >= d*d for x, y, d in points)
    assert any((2*x - d)**2 + (2*y)**2 == d*d for x, y, d in points)
    print(f'{len(points)} distinct points; all {pairs} pair distances are exactly rational.')
    print(f'{hits}/4225 mesh balls of radius 33/64 contain a witness.')
    print('Rounding to the mesh moves a point by less than 2/64, so the whole square is covered at radius 35/64.')
    print('Nevertheless, the ball centered at (1/2, 0) of radius 1/4 is missed; the nearest witness is at distance 1/2.')


if __name__ == '__main__':
    main()

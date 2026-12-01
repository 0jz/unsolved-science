from fractions import Fraction


def interface_area(radius, cube_width, box_width):
    side = 2 * radius
    x_normal = (side - 1) * side**2
    cube_transverse = 2 * (side - 1)
    box_transverse = (2 * side - 1) + (side // 2 - 1)
    transverse = side * (cube_width * cube_transverse + box_width * box_transverse)
    return x_normal + transverse


def main():
    # Tile symmetric bands with unit cubes or 1 by 1/2 by 2 boxes.
    # Count each interface once and exclude the boundary of the open window.
    radius = 4
    previous_radius = 0
    widths = [0, 0]
    densities = []
    limits = [Fraction(3), Fraction(7, 2)]
    for band in range(6):
        kind = band % 2
        widths[kind] += 2 * (radius - previous_radius)
        side = 2 * radius
        density = Fraction(interface_area(radius, *widths), side**3)
        previous_fraction = Fraction(previous_radius, radius)
        other_fraction = Fraction(widths[1 - kind], side)
        expected = limits[kind] + (limits[1 - kind] - limits[kind]) * other_fraction - Fraction(3, side)
        assert density == expected
        assert abs(density - limits[kind]) <= previous_fraction / 2 + Fraction(3, side)
        print(f'R={radius}  exact density={density}  earlier bands fraction={previous_fraction}')
        densities.append(density)
        previous_radius, radius = radius, radius**2

    gap = densities[-1] - densities[-2]
    assert gap > Fraction(499, 1000)
    print(f'Exact gap between the final two densities: {gap} > 499/1000')
    print('The earlier bands occupy fraction 1/R_previous after the first step, which tends to zero.')
    print('The two subsequence limits are 3 and 7/2, with exact gap 1/2.')


if __name__ == '__main__':
    main()

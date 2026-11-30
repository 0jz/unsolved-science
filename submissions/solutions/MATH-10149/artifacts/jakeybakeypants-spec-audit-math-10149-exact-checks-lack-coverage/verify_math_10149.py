from fractions import Fraction
from math import comb


def main():
    # The standard product CW structure on T^n has C(n, k) k-cells.
    dimensions = range(1, 65)
    euler_values = [
        sum((-1)**k * comb(n, k) for k in range(n + 1))
        for n in dimensions
    ]
    assert all(value == 0 for value in euler_values)
    print(f'Exact torus checks passed: {len(euler_values)}/{len(euler_values)}')
    print('The same formula gives zero for translation tori in every positive dimension.')

    # On the punctured plane the dilation action is free and properly
    # discontinuous because it translates log(radius) by log(2).
    # Every orbit meets the compact annulus 1 <= radius <= 2.
    scale = 2
    dilation_det = scale**2
    orbit_dets = [Fraction(dilation_det)**k for k in range(-3, 4)]
    assert dilation_det == 4 and dilation_det != 1
    print('Translation torus holonomy determinant group: {1}')
    print('Dilation quotient holonomy determinant group: 4^Z')
    print('Exact determinant samples for the dilation quotient:', ', '.join(map(str, orbit_dets)))

    # Affine isomorphisms conjugate linear holonomy, preserving determinants.
    print('Coverage witness: the compact affine dilation quotient lies outside the translation-torus family, even if every positive dimension is checked.')


if __name__ == '__main__':
    main()

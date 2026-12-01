from fractions import Fraction as Q


def main():
    threshold = Q(1, 4)
    # Use the nonnegative sign convention Delta = -y^2*(d_x^2+d_y^2).
    # Delta(y^s) = s*(1-s)*y^s. Pullback by a hyperbolic isometry
    # commutes with Delta, so the same identity holds for each term of E(z,s).
    constant_eigenvalue = Q(0)
    s = 2
    eisenstein_eigenvalue = Q(s * (1 - s))
    assert constant_eigenvalue < threshold and eisenstein_eigenvalue < threshold

    # The standard PSL(2,Z) fundamental domain contains the width-one
    # strip y >= 1 and lies inside the width-one strip y >= 1/2.
    # Integrating y^-2 gives these exact bounds on the squared L2 norm of 1.
    norm_lower, norm_upper = Q(1), Q(2)
    cusp_average = Q(1)  # Integral of 1 over one period at infinity.
    assert 0 < norm_lower <= norm_upper and cusp_average != 0
    print(f'Invariant constant: eigenvalue {constant_eigenvalue}; squared L2 norm in [{norm_lower}, {norm_upper}]; cusp average {cusp_average}.')

    # In the convergent Eisenstein series E(z,2), the identity-coset
    # term is y^2 and all other terms are positive. Thus on the same
    # strip |E(z,2)|^2 dA is bounded below by y^2 dx dy.
    def mass_lower_bound(height):
        return Q(height**3 - 1, 3)

    assert mass_lower_bound(10) == 333
    assert mass_lower_bound(100) == 333333
    print(f'Nonconstant polynomial-growth E(z,2): eigenvalue {eisenstein_eigenvalue}; exact cusp-strip squared-mass lower bounds {mass_lower_bound(10)} at height 10 and {mass_lower_bound(100)} at height 100.')
    print('The cubic lower bound diverges. Both eigenvalues are below 1/4, but neither eigenfunction is cuspidal.')


if __name__ == '__main__':
    main()

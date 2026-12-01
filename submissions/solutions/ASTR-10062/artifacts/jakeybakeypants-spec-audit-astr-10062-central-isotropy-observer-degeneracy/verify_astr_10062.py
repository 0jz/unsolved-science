from fractions import Fraction


def expansion(time, radius, bang_time_coefficient):
    # Marginally bound Lemaître–Tolman–Bondi dust with G=c=1.
    # M(r) = 2*r**3/9 and t_B(r) = -a*r**2 give R = r*u**(2/3).
    offset = bang_time_coefficient * radius**2
    u = time + offset
    v = 3 * time + 7 * offset
    # R_r = v/(3*u**(1/3)). H_radial = d_t(log(R_r)).
    # H_transverse = d_t(log(R)), extended continuously to r=0.
    return 3 / v - 1 / (3 * u), 2 / (3 * u)


def main():
    time = Fraction(1)
    center = Fraction(0)
    outer_radius = Fraction(1)
    homogeneous = Fraction(0)
    inhomogeneous = Fraction(1)

    central_slopes = expansion(time, center, homogeneous)
    assert central_slopes == expansion(time, center, inhomogeneous)
    assert central_slopes == (Fraction(2, 3), Fraction(2, 3))
    homogeneous_outer = expansion(time, outer_radius, homogeneous)
    assert homogeneous_outer == central_slopes
    radial, transverse = expansion(time, outer_radius, inhomogeneous)
    assert (radial, transverse) == (Fraction(2, 15), Fraction(1, 3))
    ratio = transverse / radial
    assert ratio == Fraction(5, 2)

    print(f'Both models have isotropic central local redshift-distance slope {central_slopes[0]}.')
    print(f'At r=1, homogeneous radial and transverse slopes are both {homogeneous_outer[0]}.')
    print(f'At r=1, inhomogeneous radial slope = {radial}, transverse slope = {transverse}.')
    print(f'Inhomogeneous off-center transverse-to-radial slope ratio = {ratio}.')


if __name__ == '__main__':
    main()

from fractions import Fraction as Q

# Reduced units at fixed temperature. The two phases have
# F_i(V) = (V - a_i)**2 / 2 + c_i, with V > 0.
# Minimizing F_i(V) + p*V gives V_i(p) = a_i - p and
# G_i(p) = c_i + a_i*p - p*p/2 whenever a_i - p > 0.

def volume(a, p):
    return a - p


def gibbs(a, c, p):
    return c + a*p - p*p/2


a, b = Q(10), Q(8)
lo, hi = Q(0), Q(4)
# Over the entire interval both minimizers are interior because
# their affine volumes decrease to strictly positive endpoints.
assert volume(a, hi) == 6 and volume(b, hi) == 4
# Both models share the same branch volume coefficients and
# pressure derivatives exactly: V_A = 10-p and V_B = 8-p.
# Their Gibbs gaps are affine because the quadratic terms cancel.
slope = b - a
assert slope == -2

for offset in (Q(4), Q(10)):
    def gap(p):
        return gibbs(b, offset, p) - gibbs(a, Q(0), p)

    left, right = gap(lo), gap(hi)
    assert (left, right) == (offset, offset + slope*hi)
    assert left > 0
    assert gibbs(a, Q(0), lo) == 0
    print(f'Offset {offset}: Gibbs gap at endpoints = {left}, {right}')
    if right < 0:
        transition = -offset / slope
        assert lo < transition < hi and gap(transition) == 0
        va, vb = volume(a, transition), volume(b, transition)
        assert (transition, va, vb) == (2, 8, 6)
        print(f'Unique equilibrium transition at p={transition}; volume jumps from {va} to {vb}')
    else:
        assert offset == 10 and right == 2
        print(f'No transition on [{lo}, {hi}]; minimum Gibbs gap = {right}')

print('Both models have exactly V_A(p)=10-p and V_B(p)=8-p throughout the interval.')
print('Both start in phase A with equilibrium Gibbs energy zero, but their phase diagrams differ.')

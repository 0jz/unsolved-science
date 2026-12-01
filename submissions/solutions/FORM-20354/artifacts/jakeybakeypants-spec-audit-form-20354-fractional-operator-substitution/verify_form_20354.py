from fractions import Fraction as Q
from math import factorial


def atan_bounds(q):
    # An even number of terms gives a lower bound for atan(1/q).
    lower = sum(Q((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(8))
    return lower, lower + Q(1, 17*q**17)


# Machin's identity gives rational bounds on a = pi/2.
l5, h5 = atan_bounds(5)
l239, h239 = atan_bounds(239)
a_lo, a_hi = 8*l5 - 2*h239, 8*h5 - 2*l239
assert 0 < a_lo < a_hi < 2

# On (-a,a), the Dirichlet Laplacian has eigenfunction cos(x)
# with eigenvalue 1, so its spectral square root also has eigenvalue 1.
# For the restricted square root, extend cos(x) by zero outside (-a,a).
# Its value at zero is (2/pi) times the sum of the integrals of
# (1-cos(y))/y**2 from 0 to a and 1/y**2 from a to infinity.
# Integration by parts cancels the boundary terms since cos(a)=0.
# The result is Si(a)/a. Integrate the sine Taylor series termwise.
# For 0 < a < 2, the resulting absolute terms decrease to zero.
lower, upper = Q(0), Q(0)
for k in range(8):
    denom = (2*k+1)*factorial(2*k+1)
    lo, hi = a_lo**(2*k)/denom, a_hi**(2*k)/denom
    if k % 2 == 0:
        lower, upper = lower + lo, upper + hi
    else:
        lower, upper = lower - hi, upper - lo
upper += a_hi**16 / (17*factorial(17))
assert Q(8726, 10000) < lower <= upper < Q(8727, 10000)
assert Q(-1274, 10000) < lower - 1 <= upper - 1 < Q(-1273, 10000)
print('Spectral square-root eigenpair: eigenvalue 1, exact zero residual.')
print('Restricted square-root value at x=0: certified in (0.8726, 0.8727).')
print('Restricted residual for the same claimed eigenpair at x=0: certified in (-0.1274, -0.1273).')
print('All interval comparisons were performed with exact rational arithmetic.')

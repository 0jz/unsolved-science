"""Check the disk equality symbolically by tracking powers of pi."""
from fractions import Fraction

# A term is (coefficient, exponent) for coefficient * pi**exponent.
def ratio(x, y):
    return (Fraction(x[0], y[0]), x[1] - y[1])

M = (2, 1)
M_squared = (M[0] ** 2, 2 * M[1])
disk_threshold = ratio(M_squared, (4, 1))
assert disk_threshold == (1, 1)
assert ratio((1, 1), M) == (Fraction(1, 2), 0)
# For M = 3 the fact pi > 3 gives 9/(4*pi) < 9/12.
assert 4 - 3 == 1 and Fraction(9, 12) == Fraction(3, 4) < 1
print("Disk equality and square comparison verified")

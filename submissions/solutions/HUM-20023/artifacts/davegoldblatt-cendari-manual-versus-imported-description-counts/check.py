from fractions import Fraction

war, medieval, unknown = 3000, 1000, 500
total = war + medieval + unknown
assert Fraction(war, war + medieval) == Fraction(3, 4)
assert Fraction(1000, 1000 + 1000) == Fraction(1, 2)
assert Fraction(war, total) == Fraction(2, 3)
assert Fraction(war + unknown, total) == Fraction(7, 9)
print("Shares computed using rounded published counts")

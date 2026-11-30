from math import asin, degrees, isclose

mj_in_solar = 9.546e-4
host = 1.0  # Hypothetical stellar mass in solar masses.
m1, m2 = 4.6, 13.0  # Companion masses in Jupiter masses.
a1 = 5.2  # Relative semimajor axis in AU for the edge-on model.
total1 = host + m1 * mj_in_solar
total2 = host + m2 * mj_in_solar
a2 = a1 * (total2 / total1) ** (1 / 3)  # Fixed period.

# Stellar barycentric semimajor axes in AU.
reflex1 = a1 * m1 * mj_in_solar / total1
reflex2 = a2 * m2 * mj_in_solar / total2
sin_i2 = (m1 / m2) * (total2 / total1) ** (2 / 3)
i2 = degrees(asin(sin_i2))
assert isclose(reflex1, reflex2 * sin_i2, rel_tol=1e-12)
assert isclose(a1**3 / total1, a2**3 / total2, rel_tol=1e-12)
assert 3 <= a1 <= 7 and 3 <= a2 <= 7
assert 0.3 <= m1 <= 5 < m2
print(round(i2, 2), round(a2, 2), round(reflex2 / reflex1, 2))

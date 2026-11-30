"""Order synthetic examinations by two exposure summaries."""
from fractions import Fraction

dlp = [sum([1000, 1000]), 1000]
organ_dose = [2 * Fraction(21, 10), 14]
assert dlp[0] > dlp[1] and organ_dose[0] < organ_dose[1]
assert organ_dose[1] / organ_dose[0] == Fraction(10, 3)
index = [10, 10]
reference = [15, Fraction(15, 2)]
assert index[0] == index[1] and reference[0] / reference[1] == 2
print(dlp, organ_dose)

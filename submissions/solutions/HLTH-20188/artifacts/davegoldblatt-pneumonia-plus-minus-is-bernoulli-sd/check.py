import math
from fractions import Fraction
n_resections = 312
pneumonia = 76
pct_pneumonia_printed = 24.4
pm_printed = 0.43
early = 60
documented = 44
organisms_total = 56
organism_counts = [10, 8, 1, 2, 1, 9, 2, 15, 3, 1, 4]

import math
from fractions import Fraction
assert sum(organism_counts) == organisms_total
assert round(100*pneumonia/n_resections, 1) == pct_pneumonia_printed
assert round(100*early/pneumonia, 1) == 78.9
assert round(100*documented/pneumonia, 1) == 57.9
p = Fraction(pneumonia, n_resections)
var = p*(1 - p)
sd = math.sqrt(var)
sd_sample = math.sqrt(var*Fraction(n_resections, n_resections - 1))
se = sd/math.sqrt(n_resections)
assert round(sd, 2) == pm_printed
assert round(sd_sample, 2) == pm_printed
assert round(100*se, 2) == 2.43
ratio = 100*se/pm_printed
assert 5.6 < ratio < 5.7
n_if_se = float(var)/(pm_printed/100)**2
assert 9900 < n_if_se < 10030
assert n_if_se > 30*n_resections
z = 1.96
pf = float(p)
den = 1 + z*z/n_resections
center = (pf + z*z/(2*n_resections))/den
half = z*math.sqrt(pf*(1 - pf)/n_resections + z*z/(4*n_resections*n_resections))/den
lo = center - half
hi = center + half
assert round(100*lo, 1) == 19.9
assert round(100*hi, 1) == 29.4
print(round(sd, 4), round(100*se, 2), round(ratio, 2), round(n_if_se), round(100*lo, 1), round(100*hi, 1))

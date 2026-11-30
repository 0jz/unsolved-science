import math
from fractions import Fraction
n_double = 127
no_popf = 48
biochemical_leak = 60
grade_b_double = 19
grade_c_double = 0
pct_b_double_printed = 14.9
n_control = 94
pct_b_control = 33
pct_c_control = 3.2
p_printed = 0.00026

import math
def chi2_2x2(x1, n1, x2, n2, yates):
    import math
    N = n1 + n2
    d = abs(x1*(n2 - x2) - (n1 - x1)*x2)
    if yates:
        d = max(d - N/2, 0)
    chi2 = N*d*d/(n1*n2*(x1 + x2)*(N - x1 - x2))
    return chi2, math.erfc(math.sqrt(chi2/2))
assert no_popf + biochemical_leak + grade_b_double + grade_c_double == n_double
b_fits = []
c_fits = []
for k in range(n_control + 1):
    if abs(100*k/n_control - pct_b_control) < 0.5:
        b_fits.append(k)
    if abs(100*k/n_control - pct_c_control) < 0.05:
        c_fits.append(k)
assert b_fits == [31] and c_fits == [3]
b_ctrl = b_fits[0]
c_ctrl = c_fits[0]
cr_double = grade_b_double + grade_c_double
cr_ctrl = b_ctrl + c_ctrl
assert (cr_double, cr_ctrl) == (19, 34)
assert round(100*cr_double/n_double, 1) == 15.0
assert int(1000*grade_b_double/n_double)/10 == pct_b_double_printed
assert round(100*cr_ctrl/n_control, 1) == 36.2
chi2_cr, p_cr = chi2_2x2(cr_double, n_double, cr_ctrl, n_control, False)
assert round(chi2_cr, 2) == 13.33
assert abs(p_cr - p_printed) < 5e-6
chi2_y, p_y = chi2_2x2(cr_double, n_double, cr_ctrl, n_control, True)
assert round(chi2_y, 1) == 12.2 and 0.00045 < p_y < 0.00052
chi2_b, p_b = chi2_2x2(grade_b_double, n_double, b_ctrl, n_control, False)
assert round(chi2_b, 1) == 10.0 and 0.0014 < p_b < 0.0017
chi2_c, p_c = chi2_2x2(grade_c_double, n_double, c_ctrl, n_control, False)
assert round(chi2_c, 1) == 4.1 and 0.03 < p_c < 0.06
rows = [[n_double - cr_double, grade_b_double, grade_c_double], [n_control - cr_ctrl, b_ctrl, c_ctrl]]
N = n_double + n_control
s = 0
for i in range(2):
    for j in range(3):
        s += rows[i][j]**2/(sum(rows[i])*(rows[0][j] + rows[1][j]))
chi2_3 = N*(s - 1)
p_3 = math.exp(-chi2_3/2)
assert round(chi2_3, 1) == 15.0 and 0.0005 < p_3 < 0.0006
for alt in (p_y, p_b, p_c, p_3):
    assert abs(alt - p_printed) > 1e-4
rd = cr_ctrl/n_control - cr_double/n_double
assert round(100*rd, 1) == 21.2
any_double = biochemical_leak + cr_double
assert round(100*any_double/n_double, 1) == 62.2
print(round(chi2_cr, 3), p_cr, p_y, p_b, p_c, p_3, round(100*rd, 1))

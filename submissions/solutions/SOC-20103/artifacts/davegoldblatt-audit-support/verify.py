from math import comb
from fractions import Fraction as F
def miss(m):return F(comb(76,m),comb(80,m)) if m<=76 else F(0)
m=next(i for i in range(81) if miss(i)<=F(1,20))
assert miss(m-1)>F(1,20)>=miss(m)
print('Detection for 16 extra checks:',round(float(100*(1-miss(16))),4),'%')
print('Minimum extra checks for 95% detection:',m)

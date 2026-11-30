from fractions import Fraction as F
def unpack(a,b,c):
    assert a>=b>=c
    return a-b,b-c,a-c,F(c,a)
whole=unpack(49789,36310,31283)
local=unpack(11100,6788,4515)
for label,line in [('program',whole),('local liquidity',local)]:
    print(label,'first, second and total shortfall (EUR millions)',line[:3],'paid/appropriated',round(100*float(line[3]),2))
print('local share of total shortfall',round(float(100*F(local[2],whole[2])),2),'percent')
assert whole[:3]==(13479,5027,18506) and local[:3]==(4312,2273,6585)

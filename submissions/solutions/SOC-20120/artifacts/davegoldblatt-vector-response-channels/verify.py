from fractions import Fraction as F
single=[(5,2),(15,0),(5,0),(11,1),(7,0),(15,0)]
double=[(6,0),(5,5),(3,1),(2,0),(1,0),(1,0)]
rate=lambda rs:F(sum(o for n,o in rs),sum(n for n,o in rs))
s,d,leave=rate(single),rate(double),rate(double[:1]+double[2:])
assert sum(n for n,o in single+double)==76 and sum(o for n,o in single+double)==9
print('Single, dual, dual without n-tuple+endpoints:',s,d,leave)
print('Difference dual minus single, all and leave-out (pp):',round(float(100*(d-s)),3),round(float(100*(leave-s)),3))

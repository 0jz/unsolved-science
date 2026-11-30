from fractions import Fraction as F
bound=lambda hundredths:(F(2*hundredths-1,200),F(2*hundredths+1,200))
a,b,c,d=map(bound,[41,29,20,12]);prod=(a[0]*b[0],a[1]*b[1]); sm=(c[0]+d[0],c[1]+d[1])
assert max(prod[0],d[0])<=min(prod[1],d[1]) and sm[0]>c[1]
print('Path product rounding range:',list(map(float,prod)),'direct + indirect rounding range:',list(map(float,sm)))
print('Smallest discrepancy relative to printed total:',float(sm[0]-c[1]))

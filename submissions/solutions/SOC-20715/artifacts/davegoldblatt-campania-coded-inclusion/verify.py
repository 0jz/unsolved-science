from fractions import Fraction as F
def compatible(n):return [k for k in range(n+1) if F(415,100)<=100*F(k,n)<F(425,100)]
listed=sum([54,308,225,487,20]);assert listed==1094
for n in (1097,listed,595):print('Denominator',n,'numerators rounding to 4.2%:',compatible(n))
assert compatible(1097)==compatible(listed)==[46] and compatible(595)==[25]
print('Affected teachers if each makes at most 2 mentions:',(46+1)//2,'to',46)

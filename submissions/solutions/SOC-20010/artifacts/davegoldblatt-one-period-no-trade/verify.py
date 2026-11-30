from fractions import Fraction as F
returns=[F('0.8'),F('1.3')];spread=F('.02')
def numerator(z,cost):
    l,h=returns
    return (l-1-cost)*(1+z*(h-1))+(h-1-cost)*(1+z*(l-1))
def zero(cost):
    a=numerator(0,cost);return a/(a-numerator(1,cost))
l,h=zero(spread),zero(-spread)
assert 0<l<h
for i in range(1,1000):
    z=F(i,1000)
    assert (l<=z<=h)==(numerator(z,spread)<=0<=numerator(z,-spread))
print('Unconstrained derivative thresholds:',l,h)
print('Feasible no-trade interval on [0,1]:',l,min(1,h))

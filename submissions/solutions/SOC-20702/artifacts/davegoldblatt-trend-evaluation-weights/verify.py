from fractions import Fraction as F
from itertools import product
w=F(165,973); rates=[F(10,165),F(10,808)]
def difference(a,b):return (a+b)/2-(w*a+(1-w)*b)
grid=[F(k,10) for k in range(11)]
bound=max(abs(difference(a,b)) for a,b in product(grid,repeat=2))
assert bound==F(1,2)-w
print('Inclusion probabilities by predicted class:',*rates)
print('Maximum absolute discrepancy:',f'{100*float(bound):.4f} pp')
print('If agreement is 0.9 vs 0.6, equal-class and corpus estimates:',0.75,round(float(w*F(9,10)+(1-w)*F(6,10)),4))

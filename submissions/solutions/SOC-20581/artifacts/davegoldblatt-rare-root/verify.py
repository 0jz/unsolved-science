from fractions import Fraction as F
from itertools import product
q=F(1,10);m=5;a=(1-q)**m;p=a/(1+a)
risks=[]
for theta in (F(0),q):
    risk=0
    for draws in product((0,1),repeat=m):
        mass=theta**sum(draws)*(1-theta)**(m-sum(draws))
        choose_q=1 if any(draws) else p
        risk+=mass*(choose_q if theta==0 else 1-choose_q)
    risks.append(risk)
assert risks==[p,p]
m=0;q=F(1,100)
while (1-q)**m/(1+(1-q)**m)>F(1,20):m+=1
print('Exact worst-case risk, q=.1 and five queries:',p)
print('Smallest query count for 5% worst-case risk at q=.01:',m)

from fractions import Fraction as F
p=[5,280,490,775,818,1221,2205,1845,1361,1001]
solutions=[]
for n in range(1,2266):
 cs=[(x*n+5000)//10000 for x in p]
 if sum(cs)==n and all(2*abs(10000*c-x*n)<=n for c,x in zip(cs,p)):solutions.append((n,cs))
assert len(solutions)==1
n,c=solutions[0]
print('Unique denominator and counts in order 0..9:',n,c)
print('Unrepresented from 2265:',2265-n)
print('All-survey no-comfort bounds (%), allowing unknown statuses:',[round(100*float(F(k,2265)),3) for k in [c[-1],c[-1]+2265-n]])

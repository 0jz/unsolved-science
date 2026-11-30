from fractions import Fraction as F
from itertools import product
for e in (F(1,100),F(1,1000),F(1,10000)):
 u=[[F(1,3)-2*e,F(1,3)+e,F(1,3)+e],[0,F(1,2),F(1,2)]]
 values=[];ef=[]
 for owners in product(range(2),repeat=3):
  b=[[j for j,k in enumerate(owners) if k==i] for i in (0,1)]
  def val(i,items):return sum((u[i][j] for j in items),F())
  welfare=val(0,b[0])+val(1,b[1]);values.append(welfare)
  if all(val(i,b[i])>=val(i,b[1-i])-max((u[i][j] for j in b[1-i]),default=0) for i in (0,1)):ef.append(welfare)
 assert max(values)==F(4,3)-2*e and max(ef)==F(7,6)-e
 print('epsilon',e,'optimal',max(values),'EF1 optimal',max(ef),'ratio',max(values)/max(ef))

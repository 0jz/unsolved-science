from fractions import Fraction as F
for name,sa,mc in [('lecture',1865,1166),('guided',1109,716)]:
 lo=F(2*mc-1,2*sa+1); hi=F(2*mc+1,2*sa-1)
 assert F(1,2)<lo<hi<1 and F(sa,2)<mc<sa
 print(name,'short/MC pooled-SD ratio at crossover:',round(mc/sa,6),'rounding envelope:',round(float(lo),6),round(float(hi),6))
 print('SA share of raw composite gain when SD ratio is 0.5 or 1:',[round(float(r*sa/(r*sa+mc)),4) for r in (F(1,2),F(1))])

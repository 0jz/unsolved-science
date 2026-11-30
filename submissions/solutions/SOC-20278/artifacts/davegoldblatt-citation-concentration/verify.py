from fractions import Fraction as F
N=66;possible=[k for k in range(1000) if F(12875,1000)<=F(k,N)<F(12885,1000)]
assert possible==[850]
T=possible[0];top=sum([243,120,120]);assert top>T/2
print('Unique total citations:',T,'top-three share (%):',round(100*top/T,3),'rest mean:',round((T-top)/(N-3),3))

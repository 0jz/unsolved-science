from decimal import Decimal as D
def row(*s):return [D(x) for x in s]
a=row('21.1','30.5','-9.4');b=row('10.0','10.1','-0.2')
for year,t in [(2009,a),(2014,b)]:print(year,'gross',sum(t[:2]),'published net',t[2],'difference of rounded components',t[0]-t[1])
out=a[1]-b[1];inn=a[0]-b[0]
assert sum(a[:2])-sum(b[:2])==D('31.5') and b[2]-a[2]==D('9.2')
print('Fall in outward/inward moves',round(out/inn,3))

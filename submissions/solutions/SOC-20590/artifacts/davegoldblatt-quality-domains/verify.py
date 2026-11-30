from collections import Counter
data={'Mahoney1988':'2233133','Seifer1991':'2112132','Kim2005':'2112121','Phaneuf2007':'3133323','Phaneuf2011':'2232122','James2013':'3232133','Glanemann2013':'2112312','LamCassettari2015':'2212111','Sealy2016':'2212111','Platje2018':'2112111'}
def score(d):return min(3,1+d.count(3))
unchanged=[]
for k,s in data.items():
    *d,overall=map(int,s)
    assert score(d)==overall
    other=[score(d[:i]+[z]+d[i+1:]) for i in range(6) for z in [1,2,3] if z!=d[i]]
    assert len(other)==12
    if all(z==overall for z in other):unchanged.append(k)
print('Published overall counts:',dict(sorted(Counter(int(s[-1]) for s in data.values()).items())))
print('Studies retaining classification after any one-domain change:',', '.join(unchanged))

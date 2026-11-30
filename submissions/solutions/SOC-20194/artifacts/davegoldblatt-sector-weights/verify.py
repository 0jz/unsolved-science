from fractions import Fraction as F
manager=[133,58,64,84,73,67,93,55,56,49,26]
firm=[26,13,18,19,18,16,27,13,11,15,9]
assert sum(manager)==758 and sum(firm)==185
names='industrial textile electronics forestry food other-manufacturing healthcare transport finance hospitality other-services'.split()
gap=[F(m,758)-F(f,185) for m,f in zip(manager,firm)]
maxgap=sum(max(0,x) for x in gap)
assert maxgap==sum(map(abs,gap))/2 and sum(gap)==0
print('Max sector-weight gap (percentage points):',round(100*float(maxgap),4))
print('Attaining sectors:',', '.join(n for n,g in zip(names,gap) if g>0))
print('Largest absolute sector shift:',names[max(range(len(gap)),key=lambda i:abs(gap[i]))])

from fractions import Fraction as F
c,r=F('.89'),F('.97')
lo,hi=(c-F('.005'))*(r-F('.005')),(c+F('.005'))*(r+F('.005'))
assert c*r+c*(1-r)+(1-c)==1 and lo<c*r<hi
print('Scheduled opportunities',107*21)
print('Matched percent',float(100*c*r),'unrecognized',float(100*c*(1-r)),'incomplete',float(100*(1-c)))
print('Rounding-only envelope, percent',float(100*lo),float(100*hi))
print('If 90% of complete pairs are eligible, percent matched',float(100*c*r*F('.9')))

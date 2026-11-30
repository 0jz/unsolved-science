from fractions import Fraction as F
N,n=128,116
def bounds(k):return (F(k,N),F(k+N-n,N))
assert all(bounds(k)[1]-bounds(k)[0]==F(3,32) for k in range(n+1))
possible=min(k for k in range(n+1) if bounds(k)[1]>F(1,2))
guaranteed=min(k for k in range(n+1) if bounds(k)[0]>F(1,2))
print('Full-corpus interval width in points:',float(100*F(N-n,N)))
print('Reviewed positives for possible or guaranteed strict majority:',possible,guaranteed)
print('Reviewed strict majorities without guaranteed full majority:',list(range(n//2+1,guaranteed)))

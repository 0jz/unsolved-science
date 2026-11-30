"""Restore positivity to Mahler’s Z-number question and compute exact finite-prefix intervals

The card says no real x works. Zero gives fractional part zero at every iterate; Mahler starts with a positive number. To test a positive candidate beyond this correction, index the first tested iterate as y and write a_j=floor((3/2)^j y). Whenever both current and next fractional parts are below 1/2, the next integer part is ceil(3a_j/2). If a_j is even its fractional part must be <1/3; if odd it must be ≥1/3. This follows by multiplying a_j+f by 3/2. Consequently a starting integer part fixes the entire finite itinerary. Its allowed y form the intersection of the half-open intervals [a_j(2/3)^j,(a_j+1/2)(2/3)^j). The program uses exact rational endpoints and checks a midpoint for every nonempty 30-step interval, without inferring infinite survival.

Run with Python 3.10 or later.
"""

from fractions import Fraction as F
def interval(a,steps):
    low,high=F(a),F(a)+F(1,2)
    scale=F(1)
    for _ in range(steps):
        a=(3*a+1)//2
        scale*=F(2,3)
        low=max(low,scale*a);high=min(high,scale*(a+F(1,2)))
        if low>=high:return None
    return low,high
for a in range(20):
    I=interval(a,6)
    for j in range(200):
        y=F(a)+F(j,200)
        direct=all((y*F(3,2)**k)%1<F(1,2) for k in range(7))
        assert direct==(I is not None and I[0]<=y<I[1])
survivors=0
for a in range(1,1001):
    I=interval(a,30)
    if I:
        y=sum(I)/2
        assert all((y*F(3,2)**k)%1<F(1,2) for k in range(31))
        survivors+=1
print("Positive initial cells surviving 30 transitions:",survivors,"of 1000.")

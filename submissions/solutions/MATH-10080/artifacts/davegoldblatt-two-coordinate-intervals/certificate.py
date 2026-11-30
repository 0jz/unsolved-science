"""Compute two more Boolean-lattice coordinates by squaring interval sizes in the monotone-function poset

A monotone Boolean function on n+2 variables restricts at 00,01,10,11 of its last two coordinates to functions f,g,h,k on n variables. Exactly the inclusions f≤g,h≤k are required. Thus for each ordered comparable pair f≤k the choices of g,h are independent, yielding D(n+2)=Σ|[f,k]|². Encode monotone functions as truth sets, and compute interval sizes by intersecting upper and lower incidence bitsets. The code builds functions independently one coordinate at a time and recovers the known D(6)=7,828,354 using 168 four-variable functions. This exact counting decomposition is a baseline; the catalog asks about orders at least ten.

Run with Python 3.10 or later.
"""

def extend(functions,n):
    shift=1<<n
    return [f|(g<<shift) for f in functions for g in functions if f&g==f]
def two_steps(F):
    upper=[sum(1<<j for j,g in enumerate(F) if f&g==f) for f in F]
    lower=[sum(1<<j for j,g in enumerate(F) if f&g==g) for f in F]
    return sum((upper[i]&lower[j]).bit_count()**2 for i,f in enumerate(F) for j,g in enumerate(F) if f&g==f)
F=[0,1]
known=[2,3,6,20,168,7581,7828354]
for n in range(5):
    assert len(F)==known[n] and two_steps(F)==known[n+2]
    if n<4:F=extend(F,n)
print("Interval identity verified for D(2) through D(6).")

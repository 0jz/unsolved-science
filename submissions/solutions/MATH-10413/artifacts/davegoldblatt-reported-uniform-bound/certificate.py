"""Update the Gaussian moat card with the 2026 uniform component bound claim and reproducible small-step components

The catalog lists the bounded-step Gaussian prime walk question as open and cites a secondary list. OpenAI's September 26, 2026 preprint, Bounded-Step Walks on Gaussian Primes, Theorem 1.1, reports a uniform finite bound on the size of every component for each fixed step limit, including starts on the axes. Its theorem directly implies a negative answer to the distinct-prime walk question. This is a source-status correction for review; this submission does not independently verify the preprint's general theorem.

For an independent finite check, start at 1+i and explore all neighbors on the full integer lattice, without identifying rotations or reflections. A nonaxis lattice point is Gaussian prime iff its norm is a rational prime. An axis Gaussian prime has rational prime absolute coordinate congruent to 3 modulo 4. Breadth-first search tests every neighbor within each squared step bound and halts only when the queue empties: no truncating search box is used. The reported components therefore apply to that specific start, without implying uniform bounds for other starts or larger step lengths.

Run with Python 3.10 or later.
"""

from collections import deque
from functools import cache
from math import isqrt
@cache
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def gaussian(x,y):
    if x and y:return prime(x*x+y*y)
    a=abs(x or y);return a%4==3 and prime(a)
def component(step2):
    r=isqrt(step2);steps=[(a,b) for a in range(-r,r+1) for b in range(-r,r+1) if 0<a*a+b*b<=step2]
    todo=deque([(1,1)]);seen=set(todo)
    while todo:
        x,y=todo.popleft()
        for a,b in steps:
            z=(x+a,y+b)
            if z not in seen and gaussian(*z):seen.add(z);todo.append(z)
    assert all(not gaussian(x+a,y+b) or (x+a,y+b) in seen for x,y in seen for a,b in steps)
    return len(seen),max(x*x+y*y for x,y in seen)
for D, expected in {1:(3,5),2:(100,137),4:(720,2053),5:(720,2053)}.items():
    got=component(D)
    assert got==expected
    print("squared step",D,"component size and farthest squared norm",got)

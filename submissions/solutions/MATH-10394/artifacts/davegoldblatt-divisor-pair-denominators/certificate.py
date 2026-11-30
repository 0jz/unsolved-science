"""Reduce the sorted Erdős–Straus denominator search to exact divisors of a square

Order the three positive denominators x≤y≤z. Then n/4<x≤3n/4. For each such x write 4/n−1/x=A/B in lowest terms. Clearing the remaining equation gives (Ay−B)(Az−B)=B². Conversely take a positive divisor d≤B of B², put e=B²/d, and require A|d+B and A|e+B. Then y=(d+B)/A, z=(e+B)/A yield the exact solutions once x≤y. The factor positivity follows because each single reciprocal is strictly smaller than their sum. The script compares the full list, including multiplicities of repeated denominators, with an independent ordered y scan through n=140. The cited work distinguishes different arithmetic families of solutions.

Proof.lean establishes the divisor-factorization equivalence in both directions for arbitrary integers with nonzero residual numerator.

Run with Python 3.10 or later.
"""

from math import gcd,isqrt
for n in range(2,141):
    by_div=set();direct=set()
    for x in range(n//4+1,3*n//4+1):
        A,B=4*x-n,n*x
        g=gcd(A,B);A//=g;B//=g
        for d in range(1,B+1):
            if B*B%d:continue
            e=B*B//d
            if (B+d)%A or (B+e)%A:continue
            y,z=(B+d)//A,(B+e)//A
            if x<=y:by_div.add((x,y,z))
        for y in range(max(x,B//A+1),2*B//A+1):
            num,den=B*y,A*y-B
            if num%den==0 and y<=num//den:direct.add((x,y,num//den))
    assert by_div==direct and by_div
print("Complete sorted solution lists agree for every n=2..140.")
